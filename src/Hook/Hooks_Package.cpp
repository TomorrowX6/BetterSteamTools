#include "Hooks_Package.h"
#include "HookMacros.h"
#include "Hooks_Misc.h"
#include "Hooks_SteamUI.h"
#include "dllmain.h"
#include "OSTPlatform/include/Memory.h"
#include "Utils/HookSupport/VehCommon.h"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstring>
#include <format>
#include <mutex>
#include <optional>
#include <string>
#include <unordered_set>
#include <vector>

namespace {
    RESOLVE_FUNC(CUtlMemoryGrow,               void*, CUtlVector<AppId_t>*, int);
    RESOLVE_FUNC(MarkLicenseAsChanged,         int64, void*, uint32, bool);
    using RebuildLicensesCache_t = void(__fastcall*)(void*);
    RebuildLicensesCache_t oRebuildLicensesCache = nullptr;

    CAPTURE_THIS_FUNC(GetPackageInfo, PackageInfo*,g_pCPackageInfo,void* pThis, uint32 packageId, uint64 accessToken);

    void* g_pCUser = nullptr;
    PackageInfo* g_pInjectedPackageInfo = nullptr;
    bool  g_licenseInitialized = false;

    // Dynamically resolved from ProcessPendingLicenseUpdates / RunPendingLicensesCheck
    // machine code at Install() time (zero hardcoded build offsets).
    ptrdiff_t g_needsRebuildLicensesCacheOffset = -1; // CUser::m_bNeedsRebuildLicensesCache
    ptrdiff_t g_pendingLicensesCheckOffset      = -1; // CUser::m_bPendingLicensesCheck

    // Guards Package 0's AppIdVec edits and license refresh state across
    // SteamClient's main thread and LuaFileWatcher's thread.
    std::recursive_mutex g_licenseMutex;
    std::atomic<bool> g_pendingLuaSync{false};
    std::atomic<bool> g_needsCacheRebuild{false};
    std::atomic<bool> g_licenseRefreshPending{false};
    std::atomic<bool> g_allowSkipOnNextAttempt{false};
    std::chrono::steady_clock::time_point g_pendingRefreshSince{};
    std::chrono::steady_clock::time_point g_lastRefreshAttempt{};
    std::chrono::steady_clock::time_point g_lastMainThreadRun{};
    uint32_t g_pendingRefreshAttempts = 0;
    thread_local bool g_inLicenseRefresh = false;

    constexpr auto kLicenseRetryInterval         = std::chrono::milliseconds(500);
    constexpr auto kLicenseSkipFallbackDelay     = std::chrono::seconds(8);
    constexpr auto kMainThreadWakeFallbackDelay  = std::chrono::seconds(2);
    constexpr uint32_t kMaxLicenseRetryAttempts  = 30;

    constexpr PackageId_t kInjectedPackageId = 0;
    constexpr uint64_t kInjectedPkgAccessToken = 10660652434190618804ull;

    // ── Dynamic resolver for RebuildLicensesCache and CUser dirty flags ─────
    int32_t ReadInt32LE(const uint8_t* p) {
        int32_t v = 0;
        std::memcpy(&v, p, sizeof(v));
        return v;
    }

    uint16_t ReadUInt16LE(const uint8_t* p) {
        uint16_t v = 0;
        std::memcpy(&v, p, sizeof(v));
        return v;
    }

    uint32_t ReadUInt32LE(const uint8_t* p) {
        uint32_t v = 0;
        std::memcpy(&v, p, sizeof(v));
        return v;
    }

    bool IsRangeInImage(const OSTPlatform::Memory::ModuleImage& img, const uint8_t* ptr, size_t len) {
        if (!img.base || !ptr || len == 0 || len > img.size) return false;
        const uintptr_t baseAddr = reinterpret_cast<uintptr_t>(img.base);
        const uintptr_t ptrAddr  = reinterpret_cast<uintptr_t>(ptr);
        if (ptrAddr < baseAddr || (ptrAddr - baseAddr) > (img.size - len)) return false;
        return OSTPlatform::Memory::IsReadable(ptr, len);
    }

    bool HasRipRelStringRef(const OSTPlatform::Memory::ModuleImage& img,
                            const uint8_t* funcPtr,
                            const char* needle) {
        constexpr size_t kProbeLen = 0x80;
        const size_t needleLen = std::strlen(needle) + 1;
        if (!IsRangeInImage(img, funcPtr, kProbeLen)) return false;

        for (size_t i = 0; i + 7 <= kProbeLen; ++i) {
            if ((funcPtr[i] == 0x48 || funcPtr[i] == 0x4C) &&
                funcPtr[i + 1] == 0x8D &&
                (funcPtr[i + 2] & 0xC7) == 0x05) {
                const int32_t disp = ReadInt32LE(funcPtr + i + 3);
                const uint8_t* strPtr = funcPtr + i + 7 + disp;
                if (IsRangeInImage(img, strPtr, needleLen) &&
                    std::memcmp(strPtr, needle, needleLen) == 0) {
                    return true;
                }
            }
        }
        return false;
    }

    // Matches `cmp byte ptr [reg + disp32], 0` followed shortly by
    // `mov byte ptr [reg + disp32], 0` before a `call` site, verifying both
    // displacements are identical. Supports standard [reg+disp32] and SIB 0x24.
    bool MatchFlagClearAndCmpBeforeCall(const uint8_t* win, size_t callIdx, ptrdiff_t& outOffset) {
        constexpr ptrdiff_t kMinCUserFlagOff = 0x100;
        constexpr ptrdiff_t kMaxCUserFlagOff = 0x20000;

        const size_t movStart = callIdx > 24 ? callIdx - 24 : 0;
        for (size_t j = callIdx; j > movStart; ) {
            --j;
            if (win[j] != 0xC6) continue;
            if (j + 7 > callIdx) continue;

            const uint8_t modrm = win[j + 1];
            if ((modrm & 0xF8) != 0x80) continue;

            ptrdiff_t movDisp = -1;
            if ((modrm & 7) != 4) {
                if (win[j + 6] != 0x00) continue;
                movDisp = ReadInt32LE(win + j + 2);
            } else if (j + 8 <= callIdx && win[j + 2] == 0x24 && win[j + 7] == 0x00) {
                movDisp = ReadInt32LE(win + j + 3);
            } else {
                continue;
            }

            if (movDisp < kMinCUserFlagOff || movDisp > kMaxCUserFlagOff) continue;

            const size_t cmpStart = j > 0x60 ? j - 0x60 : 0;
            for (size_t k = cmpStart; k + 7 <= j; ++k) {
                if (win[k] != 0x80) continue;
                const uint8_t cmpModrm = win[k + 1];
                if ((cmpModrm & 0xF8) != 0xB8) continue;

                ptrdiff_t cmpDisp = -1;
                if ((cmpModrm & 7) != 4) {
                    if (win[k + 6] != 0x00) continue;
                    cmpDisp = ReadInt32LE(win + k + 2);
                } else if (k + 8 <= j && win[k + 2] == 0x24 && win[k + 7] == 0x00) {
                    cmpDisp = ReadInt32LE(win + k + 3);
                } else {
                    continue;
                }

                if (cmpDisp == movDisp) {
                    outOffset = movDisp;
                    return true;
                }
            }
        }
        return false;
    }

    void ResolveLicenseCacheControls(const uint8_t* rawProcessPending) {
        oRebuildLicensesCache = nullptr;
        g_needsRebuildLicensesCacheOffset = -1;
        g_pendingLicensesCheckOffset = -1;

        if (!rawProcessPending) return;
        const auto imgOpt = OSTPlatform::Memory::GetModuleImage(client_hModule);
        if (!imgOpt) return;
        const auto& img = *imgOpt;

        // 1. Inside ProcessPendingLicenseUpdates, locate `call CUser::RebuildLicensesCache`
        //    (verified by its unique VProf string) and its preceding `m_bNeedsRebuildLicensesCache`
        //    check-and-clear pair.
        constexpr size_t kMaxFuncScan = 0x900;
        const size_t avail = static_cast<size_t>((img.base + img.size) - rawProcessPending);
        const size_t scanLen = (std::min)(kMaxFuncScan, avail);
        if (IsRangeInImage(img, rawProcessPending, scanLen)) {
            for (size_t i = 0; i + 5 <= scanLen; ++i) {
                if (rawProcessPending[i] != 0xE8) continue;
                const int32_t rel = ReadInt32LE(rawProcessPending + i + 1);
                const uint8_t* tgt = rawProcessPending + i + 5 + rel;
                if (HasRipRelStringRef(img, tgt, "CUser::RebuildLicensesCache")) {
                    oRebuildLicensesCache = reinterpret_cast<RebuildLicensesCache_t>(
                        const_cast<uint8_t*>(tgt));
                    MatchFlagClearAndCmpBeforeCall(rawProcessPending, i, g_needsRebuildLicensesCacheOffset);
                    LOG_PACKAGE_INFO(
                        "Resolved CUser::RebuildLicensesCache at RVA 0x{:X} (dirtyFlagOffset={})",
                        static_cast<size_t>(tgt - img.base),
                        g_needsRebuildLicensesCacheOffset >= 0
                            ? std::format("0x{:X}", static_cast<size_t>(g_needsRebuildLicensesCacheOffset))
                            : "unset");
                    break;
                }
            }
        }

        // 2. Locate CUser::RunPendingLicensesCheck (the caller of ProcessPendingLicenseUpdates)
        //    in executable PE sections to resolve `m_bPendingLicensesCheck` so hot-reloads
        //    dispatch cleanly onto Steam's own main thread.
        if (img.size >= 0x400 && IsRangeInImage(img, img.base, 0x400) &&
            img.base[0] == 'M' && img.base[1] == 'Z') {
            const uint32_t e_lfanew = ReadUInt32LE(img.base + 0x3C);
            if (e_lfanew < img.size - 0x18 && IsRangeInImage(img, img.base + e_lfanew, 0x18) &&
                std::memcmp(img.base + e_lfanew, "PE\0\0", 4) == 0) {
                const uint16_t numSections = ReadUInt16LE(img.base + e_lfanew + 6);
                const uint16_t optHdrSize  = ReadUInt16LE(img.base + e_lfanew + 20);
                const size_t secTableOff   = static_cast<size_t>(e_lfanew) + 24 + optHdrSize;

                for (uint16_t s = 0; s < numSections && g_pendingLicensesCheckOffset < 0; ++s) {
                    const size_t shOff = secTableOff + static_cast<size_t>(s) * 40;
                    if (!IsRangeInImage(img, img.base + shOff, 40)) break;

                    const uint32_t chars = ReadUInt32LE(img.base + shOff + 36);
                    constexpr uint32_t kImageScnMemExecute = 0x20000000u;
                    if ((chars & kImageScnMemExecute) == 0) continue;

                    const uint32_t vSize = ReadUInt32LE(img.base + shOff + 8);
                    const uint32_t vAddr = ReadUInt32LE(img.base + shOff + 12);
                    if (vAddr >= img.size || vSize < 5) continue;
                    const size_t secLen = (std::min)(static_cast<size_t>(vSize), img.size - vAddr);
                    const uint8_t* secPtr = img.base + vAddr;
                    if (!IsRangeInImage(img, secPtr, secLen)) continue;

                    for (size_t i = 0; i + 5 <= secLen; ++i) {
                        if (secPtr[i] != 0xE8) continue;
                        const int32_t rel = ReadInt32LE(secPtr + i + 1);
                        if (secPtr + i + 5 + rel != rawProcessPending) continue;

                        const size_t winStart = i > 0x60 ? i - 0x60 : 0;
                        if (MatchFlagClearAndCmpBeforeCall(secPtr + winStart, i - winStart,
                                                           g_pendingLicensesCheckOffset)) {
                            LOG_PACKAGE_INFO(
                                "Resolved CUser::m_bPendingLicensesCheck offset=0x{:X} from caller RVA 0x{:X}",
                                static_cast<size_t>(g_pendingLicensesCheckOffset),
                                static_cast<size_t>((secPtr + i) - img.base));
                            break;
                        }
                    }
                }
            }
        }
    }

    bool TrySetCUserFlag(void* pCUser, ptrdiff_t offset) {
        if (!pCUser || offset < 0) return false;
        auto* flag = reinterpret_cast<uint8_t*>(pCUser) + offset;
        if (!OSTPlatform::Memory::IsReadable(flag, 1)) return false;
        *reinterpret_cast<volatile uint8_t*>(flag) = 1;
        return true;
    }

    bool CUtlMemoryGrowWrap(CUtlVector<AppId_t>* pVec, int grow_size) {
        if (!oCUtlMemoryGrow) {
            LOG_PACKAGE_WARN("CUtlMemoryGrow: oCUtlMemoryGrow not ready, cannot grow");
            return false;
        }
        return oCUtlMemoryGrow(pVec, grow_size);
    }

    bool AppIdVecContains(const CUtlVector<AppId_t>& vec, AppId_t target) {
        for (uint32 i = 0; i < vec.m_Size; ++i) {
            if (vec.m_Memory.m_pMemory[i] == target) return true;
        }
        return false;
    }

    // Caller must hold g_licenseMutex. Applies Lua additions/removals to Package 0
    // and marks Package 0 as changed ONCE (so subsequent PICS retries do not reset
    // bSkipFlag on depot IDs that Steam already classified as unknown_appids).
    void ApplyPendingLuaChangesLocked(void* pCUser) {
        PackageInfo* pPkg = g_pInjectedPackageInfo;
        if (!pPkg) {
            LOG_PACKAGE_WARN("ApplyPendingLuaChanges: injected PackageInfo not ready");
            return;
        }

        std::vector<AppId_t> removals = LuaConfig::TakePendingRemovals();
        uint32_t removedCount = 0;
        for (AppId_t id : removals) {
            if (pPkg->AppIdVec.FindAndFastRemove(id)) {
                ++removedCount;
                LOG_PACKAGE_DEBUG("ApplyPendingLuaChanges: removed AppId {}", id);
            } else {
                LOG_PACKAGE_WARN("ApplyPendingLuaChanges: AppId {} not found in package AppIdVec during removal", id);
            }
        }

        std::vector<AppId_t> rawAdditions = LuaConfig::TakePendingAdditions();
        std::vector<AppId_t> uniqueAdditions;
        std::unordered_set<AppId_t> addedIds;
        uniqueAdditions.reserve(rawAdditions.size());
        for (AppId_t id : rawAdditions) {
            Hooks_SteamUI::CancelRemoval(id);
            if (addedIds.insert(id).second && !AppIdVecContains(pPkg->AppIdVec, id)) {
                uniqueAdditions.push_back(id);
            }
        }

        if (!uniqueAdditions.empty()) {
            const uint32_t oldSize = pPkg->AppIdVec.m_Size;
            if (CUtlMemoryGrowWrap(&pPkg->AppIdVec, static_cast<int>(uniqueAdditions.size()))) {
                for (size_t i = 0; i < uniqueAdditions.size(); ++i) {
                    pPkg->AppIdVec.m_Memory.m_pMemory[oldSize + i] = uniqueAdditions[i];
                    LOG_PACKAGE_DEBUG("ApplyPendingLuaChanges: inserted AppId {} at [{}]",
                                      uniqueAdditions[i], oldSize + i);
                }
            } else {
                LOG_PACKAGE_WARN("ApplyPendingLuaChanges: failed to grow AppId vector for additions");
            }
        }

        // Queue UI removals for the main-thread RunFrame hook to drain.
        size_t queuedRemovalCount = 0;
        for (AppId_t id : removals) {
            if (!addedIds.contains(id)) {
                Hooks_SteamUI::QueueRemoval(id);
                ++queuedRemovalCount;
            }
        }

        if (addedIds.empty() && removedCount == 0) {
            LOG_PACKAGE_DEBUG("ApplyPendingLuaChanges: no effective changes");
            return;
        }

        const auto now = std::chrono::steady_clock::now();
        g_pendingRefreshSince = now;
        g_lastRefreshAttempt = now;
        g_pendingRefreshAttempts = 1;
        g_needsCacheRebuild.store(true, std::memory_order_release);
        g_licenseRefreshPending.store(true, std::memory_order_release);
        g_allowSkipOnNextAttempt.store(false, std::memory_order_release);

        if (oMarkLicenseAsChanged && pCUser) {
            oMarkLicenseAsChanged(pCUser, kInjectedPackageId, true);
        }

        LOG_PACKAGE_INFO(
            "ApplyPendingLuaChanges: {} added ({} new in AppIdVec), {} removed, {} UI removals queued",
            addedIds.size(), uniqueAdditions.size(), removedCount, queuedRemovalCount);
    }

    // Hooked CUser::ProcessPendingLicenseUpdates:
    //  1. Drains hot-reloaded Lua additions/removals on Steam's own main thread.
    //  2. Ensures CUser::m_bNeedsRebuildLicensesCache is set so Steam runs
    //     CUser::RebuildLicensesCache right before SendAppLicenseUpdates — updating
    //     CUser::m_mapAppIdToLicenseIndices for BIsSubscribedDepot / BuildDepotDependency.
    //  3. Never re-calls MarkLicenseAsChanged during PICS retries so Steam's own
    //     MarkUnknownEntries (bSkipFlag=1 on pure depot IDs) stays intact.
    HOOK_FUNC(ProcessPendingLicenseUpdates, bool, void* pCUser) {
        if (pCUser && !g_pCUser) {
            g_pCUser = pCUser;
            LOG_PACKAGE_DEBUG("ProcessPendingLicenseUpdates: captured CUser {}", g_pCUser);
        }
        if (!pCUser || !oProcessPendingLicenseUpdates) {
            return false;
        }
        if (g_inLicenseRefresh) {
            return oProcessPendingLicenseUpdates(pCUser);
        }

        std::lock_guard<std::recursive_mutex> lock(g_licenseMutex);
        g_inLicenseRefresh = true;
        struct ReentrancyGuard {
            ~ReentrancyGuard() { g_inLicenseRefresh = false; }
        } reentrancyGuard;

        if (g_pendingLuaSync.exchange(false, std::memory_order_acq_rel)) {
            ApplyPendingLuaChangesLocked(pCUser);
        }
        g_lastMainThreadRun = std::chrono::steady_clock::now();

        const bool needRebuild = g_needsCacheRebuild.load(std::memory_order_acquire);
        if (needRebuild) {
            if (!TrySetCUserFlag(pCUser, g_needsRebuildLicensesCacheOffset) && oRebuildLicensesCache) {
                oRebuildLicensesCache(pCUser);
            }
        }

        const bool allowSkip = g_allowSkipOnNextAttempt.exchange(false, std::memory_order_acq_rel);
        std::optional<Hooks_Misc::ScopedSkipUnresolvedAppInfo> skipGuard;
        if (allowSkip) {
            skipGuard.emplace();
        }

        const bool processed = oProcessPendingLicenseUpdates(pCUser);
        if (processed) {
            if (needRebuild) {
                if (g_needsRebuildLicensesCacheOffset < 0 && oRebuildLicensesCache) {
                    oRebuildLicensesCache(pCUser);
                }
                g_needsCacheRebuild.store(false, std::memory_order_release);
            }
            if (g_licenseRefreshPending.exchange(false, std::memory_order_acq_rel)) {
                LOG_PACKAGE_INFO(
                    "ProcessPendingLicenseUpdates: license refresh completed (attempts={}, allowSkip={})",
                    g_pendingRefreshAttempts, allowSkip);
            }
        } else if (g_licenseRefreshPending.load(std::memory_order_acquire)) {
            LOG_PACKAGE_DEBUG(
                "ProcessPendingLicenseUpdates: deferred while PICS resolves app/depot ids (attempts={}, allowSkip={})",
                g_pendingRefreshAttempts, allowSkip);
        }

        return processed;
    }

    bool InitFakeLicenseOnce(PackageInfo* pPkg) {
        std::lock_guard<std::recursive_mutex> lock(g_licenseMutex);
        if (g_licenseInitialized) return true;

        // check package status before injecting
        if (pPkg->Status != EPackageStatus::Available) {
            LOG_PACKAGE_WARN("InitFakeLicenseOnce: package status is not Available ({}), skipping injection", static_cast<int>(pPkg->Status));
            return false;
        }

        // Inject all depots from config into the fake license.
        std::vector<AppId_t> appIds = LuaConfig::GetAllDepotIds();
        // Discard any pre-init pending queues since GetAllDepotIds() already includes them.
        (void)LuaConfig::TakePendingAdditions();
        (void)LuaConfig::TakePendingRemovals();
        g_pendingLuaSync.store(false, std::memory_order_release);

        if (!appIds.empty()) {
            uint32 oldSize = pPkg->AppIdVec.m_Size;
            uint32 numToAdd = static_cast<uint32>(appIds.size());
            LOG_PACKAGE_INFO("InitFakeLicense(PackageId={}): adding {} apps, oldSize={}", kInjectedPackageId, numToAdd, oldSize);
            if (!CUtlMemoryGrowWrap(&pPkg->AppIdVec, numToAdd)) {
                LOG_PACKAGE_WARN("InitFakeLicense(PackageId={}): failed to grow AppId vector", kInjectedPackageId);
                return false;
            }
            for (uint32 i = 0; i < numToAdd; i++)
                pPkg->AppIdVec.m_Memory.m_pMemory[oldSize + i] = appIds[i];
        }

        g_licenseInitialized = true;

        const auto now = std::chrono::steady_clock::now();
        g_pendingRefreshSince = now;
        g_lastRefreshAttempt = now;
        g_pendingRefreshAttempts = 1;
        g_needsCacheRebuild.store(true, std::memory_order_release);
        g_licenseRefreshPending.store(true, std::memory_order_release);
        g_allowSkipOnNextAttempt.store(false, std::memory_order_release);

        if (oMarkLicenseAsChanged && g_pCUser) {
            oMarkLicenseAsChanged(g_pCUser, kInjectedPackageId, true);
        }
        if (g_pCUser && oProcessPendingLicenseUpdates) {
            hkProcessPendingLicenseUpdates(g_pCUser);
        }
        return true;
    }

    bool TryInitFakeLicenseOnce() {
        if (g_licenseInitialized) return true;
        if(CAPTURE_READY(GetPackageInfo)){
            PackageInfo* pPkg = oGetPackageInfo(g_pCPackageInfo, kInjectedPackageId, kInjectedPkgAccessToken);
            if(!pPkg) {
                LOG_PACKAGE_WARN("TryInitFakeLicenseOnce: GetPackageInfo returned null for injected package");
                return false;
            }
            if(!g_pInjectedPackageInfo) g_pInjectedPackageInfo = pPkg;
            return InitFakeLicenseOnce(pPkg);
        }
        return false;
    }


    // ── Owned depot enumeration ──────────────────────────────────────────────
    // The license list arrives once at logon and is the only enumeration of
    // owned packages available; CheckAppOwnership answers one app at a time and
    // only for apps something asks about. Resolving a package to its depots
    // needs GetPackageInfo, whose `this` is captured from Steam's own first
    // call — which normally has not happened by the time the list lands. So the
    // list is parked here and drained on the next CheckAppOwnership.
    std::vector<Hooks_Package::License> g_pendingLicenses;
    bool g_ownedDepotsDumped = false;

    // Filled by the same walk that logs. Read from the donor's worker thread,
    // written from CheckAppOwnership on a Steam thread, hence the mutex.
    std::vector<uint32_t> g_ownedDepots;
    bool                  g_ownedDepotsReady = false;
    std::mutex            g_ownedDepotsMutex;

    // Formats a CUtlVector<AppId_t> as "a, b, c", capped so one enormous package
    // cannot produce an unreadable log line.
    std::string JoinIds(const CUtlVector<AppId_t>& vec, uint32 maxShown = 64) {
        std::string out;
        const uint32 shown = vec.m_Size < maxShown ? vec.m_Size : maxShown;
        for (uint32 i = 0; i < shown; ++i) {
            if (i) out += ", ";
            out += std::to_string(vec.m_Memory.m_pMemory[i]);
        }
        if (vec.m_Size > shown)
            out += " … (+" + std::to_string(vec.m_Size - shown) + " more)";
        return out;
    }

    void DumpOwnedDepots() {
        size_t totalDepots = 0, resolved = 0, unresolved = 0;
        std::vector<uint32_t> owned;

        for (const auto& lic : g_pendingLicenses) {
            PackageInfo* pPkg = oGetPackageInfo(g_pCPackageInfo, lic.packageId, lic.accessToken);
            if (!pPkg) {
                // Usually a package whose info has not been cached yet rather
                // than a real failure; logged at debug so it does not drown the
                // useful lines.
                ++unresolved;
                LOG_PACKAGE_DEBUG("OwnedDepots: package {} did not resolve (token={})",
                                  lic.packageId, lic.accessToken);
                continue;
            }

            ++resolved;
            totalDepots += pPkg->DepotIdVec.m_Size;

            for (uint32 i = 0; i < pPkg->DepotIdVec.m_Size; ++i) {
                const uint32_t depotId = pPkg->DepotIdVec.m_Memory.m_pMemory[i];
                if (depotId) owned.push_back(depotId);
            }

            LOG_PACKAGE_INFO("OwnedDepots: package {} apps={} depots={} | appids=[{}] | depotids=[{}]",
                             lic.packageId,
                             pPkg->AppIdVec.m_Size, pPkg->DepotIdVec.m_Size,
                             JoinIds(pPkg->AppIdVec), JoinIds(pPkg->DepotIdVec));
        }

        // Packages overlap heavily — the same depot arrives via several
        // licenses — so dedupe before anyone intersects against this.
        std::sort(owned.begin(), owned.end());
        owned.erase(std::unique(owned.begin(), owned.end()), owned.end());

        {
            std::lock_guard<std::mutex> lock(g_ownedDepotsMutex);
            g_ownedDepots      = std::move(owned);
            g_ownedDepotsReady = true;
        }

        LOG_PACKAGE_INFO("OwnedDepots: done — {} package(s) resolved, {} unresolved, "
                         "{} depot entr(ies), {} unique",
                         resolved, unresolved, totalDepots, g_ownedDepots.size());

        // The per-package lines above are capped by JoinIds, so for a package
        // with hundreds of depots they show a subset. This set — deduped, after
        // the walk — is the one the donor actually intersects a wanted list
        // against, and deciding what gets disclosed off a list nobody can read
        // back is not something to leave to inference. Chunked so no single
        // line is unusable, and debug-only: it is thousands of ids.
        {
            std::lock_guard<std::mutex> lock(g_ownedDepotsMutex);
            constexpr size_t kPerLine = 64;
            for (size_t i = 0; i < g_ownedDepots.size(); i += kPerLine) {
                const size_t end = (i + kPerLine < g_ownedDepots.size())
                                 ? i + kPerLine : g_ownedDepots.size();
                std::string chunk;
                for (size_t j = i; j < end; ++j) {
                    if (j > i) chunk += ", ";
                    chunk += std::to_string(g_ownedDepots[j]);
                }
                LOG_PACKAGE_DEBUG("OwnedDepots[{}-{}]: {}", i, end - 1, chunk);
            }
        }
    }


    HOOK_FUNC(CheckAppOwnership, bool, void* pObj, AppId_t appId, AppOwnership* pOwn) {
        if (!g_pCUser) {
            g_pCUser = pObj;
            LOG_PACKAGE_DEBUG("CheckAppOwnership: captured CUser {}", g_pCUser);
        }

        bool result = oCheckAppOwnership(pObj, appId, pOwn);
        TryInitFakeLicenseOnce();
        Hooks_Package::TryDumpOwnedDepots();

        if (LuaConfig::HasDepot(appId,false)) {
            if (result && pOwn->ExistInPackageNums > 1) {
                // Actually owned — record so HasDepot excludes it going forward
                LuaConfig::MarkOwned(appId);
                pOwn->ReleaseState = EAppReleaseState::Released;
            } else {
                pOwn->PackageId    = kInjectedPackageId;
                pOwn->ReleaseState = EAppReleaseState::Released;
                pOwn->bOwnsLicense = true; //This forces DLCs on steam family shared games that u dont own when adding their appid via .lua
                // Setting this free flag to false will hide it from the library UI.
                pOwn->bFreeLicense = false;
                return true;
            }
        }
        return result;
    }
}

namespace Hooks_Package {

    void OnLicenseList(std::vector<License> licenses) {
        g_pendingLicenses  = std::move(licenses);
        g_ownedDepotsDumped = false;
    }

    void TryDumpOwnedDepots() {
        if (g_ownedDepotsDumped || g_pendingLicenses.empty()) return;
        if (!CAPTURE_READY(GetPackageInfo)) return;

        // Set before dumping, not after: DumpOwnedDepots calls back into
        // steamclient, and CheckAppOwnership is what drives us — without this
        // a re-entrant call would start a second dump.
        g_ownedDepotsDumped = true;
        DumpOwnedDepots();
    }

    OwnedDepots GetOwnedDepots() {
        std::lock_guard<std::mutex> lock(g_ownedDepotsMutex);
        return {g_ownedDepotsReady, g_ownedDepots};
    }

    void Install() {
        RESOLVE_C(CUtlMemoryGrow);
        RESOLVE_C(MarkLicenseAsChanged);
        void* pProcessPending = PatternLoader::FindPattern(client_hModule, "ProcessPendingLicenseUpdates");
        if (pProcessPending) {
            ResolveLicenseCacheControls(reinterpret_cast<const uint8_t*>(pProcessPending));
        }

        ARM_CAPTURE_C(GetPackageInfo);

        HOOK_BEGIN();
        INSTALL_HOOK_C(CheckAppOwnership);
        if (pProcessPending) {
            oProcessPendingLicenseUpdates = reinterpret_cast<ProcessPendingLicenseUpdates_t>(pProcessPending);
            if (!OSTPlatform::Detour::Attach(
                    reinterpret_cast<void**>(&oProcessPendingLicenseUpdates),
                    reinterpret_cast<void*>(hkProcessPendingLicenseUpdates))) {
                oProcessPendingLicenseUpdates = nullptr;
                _ost_detour_transaction_ok_ = false;
            }
        }
        HOOK_END();
    }

    void Uninstall() {
        UNHOOK_BEGIN();
        UNINSTALL_HOOK_C(CheckAppOwnership);
        UNINSTALL_HOOK_C(ProcessPendingLicenseUpdates);
        UNHOOK_END();
    }

    void NotifyLicenseChanged() {
        const auto now = std::chrono::steady_clock::now();
        {
            std::lock_guard<std::recursive_mutex> lock(g_licenseMutex);
            if (!g_pInjectedPackageInfo) {
                LOG_PACKAGE_WARN("NotifyLicenseChanged: injected PackageInfo not ready, cannot notify");
                return;
            }

            g_pendingRefreshSince = now;
            g_lastRefreshAttempt = now;
            g_pendingRefreshAttempts = 0;
            g_allowSkipOnNextAttempt.store(false, std::memory_order_release);
            g_needsCacheRebuild.store(true, std::memory_order_release);
            g_pendingLuaSync.store(true, std::memory_order_release);
            g_licenseRefreshPending.store(true, std::memory_order_release);
        }

        // Prefer waking Steam's main thread (CUser::RunPendingLicensesCheck) so
        // AppIdVec edits, MarkLicenseAsChanged, RebuildLicensesCache, and
        // SendAppLicenseUpdates all execute on Steam's own thread with zero races.
        if (TrySetCUserFlag(g_pCUser, g_pendingLicensesCheckOffset)) {
            LOG_PACKAGE_DEBUG("NotifyLicenseChanged: signaled Steam main thread (m_bPendingLicensesCheck)");
            return;
        }

        if (g_pCUser && oProcessPendingLicenseUpdates) {
            hkProcessPendingLicenseUpdates(g_pCUser);
        }
    }

    bool HasPendingLicenseRefresh() {
        return g_licenseRefreshPending.load(std::memory_order_acquire) ||
               g_pendingLuaSync.load(std::memory_order_acquire);
    }

    void PollPendingLicenseRefresh() {
        if (!HasPendingLicenseRefresh()) return;

        bool runDirectFallback = false;
        bool pokeMainThread = false;
        {
            std::lock_guard<std::recursive_mutex> lock(g_licenseMutex);
            if (!HasPendingLicenseRefresh()) return;

            const auto now = std::chrono::steady_clock::now();
            if (now - g_lastRefreshAttempt < kLicenseRetryInterval) return;

            g_lastRefreshAttempt = now;
            ++g_pendingRefreshAttempts;

            if (g_pendingRefreshAttempts > kMaxLicenseRetryAttempts) {
                g_licenseRefreshPending.store(false, std::memory_order_release);
                g_pendingLuaSync.store(false, std::memory_order_release);
                LOG_PACKAGE_WARN(
                    "PollPendingLicenseRefresh: giving up after {} attempts",
                    g_pendingRefreshAttempts - 1);
                return;
            }

            if ((now - g_pendingRefreshSince) >= kLicenseSkipFallbackDelay) {
                g_allowSkipOnNextAttempt.store(true, std::memory_order_release);
            }

            if (g_pCUser && g_pendingLicensesCheckOffset >= 0) {
                const bool mainThreadStalled =
                    (g_lastMainThreadRun < g_pendingRefreshSince) &&
                    ((now - g_pendingRefreshSince) >= kMainThreadWakeFallbackDelay);
                if (mainThreadStalled) {
                    runDirectFallback = true;
                } else {
                    pokeMainThread = true;
                }
            } else {
                runDirectFallback = true;
            }
        }

        if (pokeMainThread) {
            if (TrySetCUserFlag(g_pCUser, g_pendingLicensesCheckOffset)) {
                return;
            }
            runDirectFallback = true;
        }

        if (runDirectFallback && g_pCUser && oProcessPendingLicenseUpdates) {
            hkProcessPendingLicenseUpdates(g_pCUser);
        }
    }
}
