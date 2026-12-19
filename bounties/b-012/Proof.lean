import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  obtain ⟨after1, hnc2⟩ : ∃ p, AccountView.nextCursor authority state = .ok p state := by
    unfold AccountView.nextCursor
    simp only [Bind.bind, SolanaM.bind, rawLoadU8, Pure.pure]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hpk : ∀ p1 p2 : Ptr, pubkeyEq p1 p2 state =
      .ok (decide (readPubkey state p1 = readPubkey state p2)) state :=
    fun p1 p2 => (pubkeyEq_ok_iff p1 p2 _ state state).mpr ⟨rfl, rfl⟩
  have step : entrypoint input state =
      if (state.readU64 input == 2) = true then
      if (state.readU64 after1 == 24) = true then
      if (state.readU8 (Input.firstAccount input) == ABI.nonDupMarker) = true then
      if (state.readU8 authority == ABI.nonDupMarker) = true then
      if (state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) != 0) = true then
      if (state.readU8 (authority + ABI.accIsSignerOffset) != 0) = true then
      if decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
          readPubkey state (after1 + 8 + state.readU64 after1)) = true then
      if (state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize) = true then
      if (state.readU64 (after1 + 8) == 1) = true then
        initializeQuota (Input.firstAccount input) authority
          (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state
      else if (state.readU64 (after1 + 8) == 2) = true then
        reserveQuota (Input.firstAccount input) authority
          (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state
      else .err Err.invalidInstructionData state
      else .err Err.invalidAccountData state
      else .err Err.illegalOwner state
      else .err Err.missingRequiredSignature state
      else .err Err.invalidAccountData state
      else .err Err.invalidAccountData state
      else .err Err.invalidAccountData state
      else .err Err.invalidInstructionData state
      else .err Err.invalidArgument state := by
    by_cases hc : state.readU64 input = 2
    · have hparse : Input.parse2 input state = .ok (Input.firstAccount input, authority,
          { ptr := after1 + 8, len := state.readU64 after1 },
          after1 + 8 + state.readU64 after1) state := by
        unfold Input.parse2 Input.numAccounts Input.skipAccounts
        simp [Bind.bind, SolanaM.bind, rawLoadU64, hc, second, hnc2,
          SolanaM.require, SolanaM.fail, SolanaM.pure, Pure.pure]
      unfold entrypoint
      simp only [Bind.bind, SolanaM.bind, Input.numAccounts, rawLoadU64, rawLoadU8, hc, hparse,
        SolanaM.require, SolanaM.fail, SolanaM.pure, Pure.pure,
        AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
        AccountView.requireSigner, AccountView.isSigner, requireKeyEq, hpk,
        AccountView.dataLen, loadU64, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true,
        UInt64.add_zero]
      by_cases h1 : (state.readU64 after1 == 24) = true <;>
      by_cases h2 : (state.readU8 (Input.firstAccount input) == ABI.nonDupMarker) = true <;>
      by_cases h3 : (state.readU8 authority == ABI.nonDupMarker) = true <;>
      by_cases h4 : (state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) != 0) = true <;>
      by_cases h5 : (state.readU8 (authority + ABI.accIsSignerOffset) != 0) = true <;>
      by_cases h6 : decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
          readPubkey state (after1 + 8 + state.readU64 after1)) = true <;>
      by_cases h7 : (state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize) = true <;>
        simp [h1, h2, h3, h4, h5, h6, h7, SolanaM.pure, SolanaM.fail, hpk] <;> split <;> (try split) <;> (try simp [SolanaM.fail]) <;> (try rfl)
    · have hc' : (state.readU64 input == 2) = false := by simp [hc]
      unfold entrypoint Input.numAccounts
      simp only [Bind.bind, SolanaM.bind, rawLoadU64, hc', SolanaM.require, SolanaM.fail, ↓reduceIte, Bool.false_eq_true]
  by_cases hs : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0
  · by_cases hk : readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · exact ⟨hs, hk⟩
    · exfalso
      have hres : ∀ a b : UInt64, reserveQuota (Input.firstAccount input) authority a b state =
          .err Err.incorrectProgramId state := by
        intro a b
        have initialized' : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 :=
          initialized
        have hk' : readPubkey state (Input.firstAccount input + ABI.accDataOffset + authorityOffset) ≠
            readPubkey state (AccountView.keyPtr authority) := hk
        unfold reserveQuota
        simp only [Bind.bind, SolanaM.bind, AccountView.readDataU64, rawLoadU64,
          UInt64.add_zero, initialized', SolanaM.require, SolanaM.pure,
          Pure.pure, requireKeyEq, hpk, hk, decide_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          SolanaM.fail]
      have hinit : ∀ a b : UInt64, ∃ c : UInt64, c ≠ 0 ∧
          initializeQuota (Input.firstAccount input) authority a b state = .err c state := by
        intro a b
        obtain ⟨hcode, -⟩ := initializeQuotaRejectsInitialized (Input.firstAccount input) authority
          a b state (by rw [initialized]; decide)
        cases hinitEq : initializeQuota (Input.firstAccount input) authority a b state with
        | ok u s' => simp [SolanaM.runEntry, hinitEq] at hcode
        | err c s' =>
          have hs' : s' = state := by
            have := initializeQuotaFailureUnchanged (Input.firstAccount input) authority a b state
            simp [SolanaM.runEntry, hinitEq] at this ⊢
            exact this (by simpa [SolanaM.runEntry, hinitEq] using hcode)
          exact ⟨c, by simpa [SolanaM.runEntry, hinitEq] using hcode, by rw [← hs']⟩
      obtain ⟨c, hc0, hinitEq⟩ := hinit (state.readU64 (after1 + 8 + 8))
        (state.readU64 (after1 + 8 + 16))
      by_cases hc : (state.readU64 input == 2) = true <;>
      by_cases h1 : (state.readU64 after1 == 24) = true <;>
      by_cases h2 : (state.readU8 (Input.firstAccount input) == ABI.nonDupMarker) = true <;>
      by_cases h3 : (state.readU8 authority == ABI.nonDupMarker) = true <;>
      by_cases h4 : (state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) != 0) = true <;>
      by_cases h5 : (state.readU8 (authority + ABI.accIsSignerOffset) != 0) = true <;>
      by_cases h6 : decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
          readPubkey state (after1 + 8 + state.readU64 after1)) = true <;>
      by_cases h7 : (state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) == quotaSize) = true <;>
      by_cases hop1 : (state.readU64 (after1 + 8) == 1) = true <;>
      by_cases hop2 : (state.readU64 (after1 + 8) == 2) = true <;>
        simp [step, hc, h1, h2, h3, h4, h5, h6, h7, hop1, hop2, SolanaM.runEntry, hres,
          hinitEq, hc0] at accepted <;> first | exact absurd accepted.1 (by decide) | exact hc0 accepted.1
  · exfalso
    have hs' : ¬ ((state.readU8 (authority + ABI.accIsSignerOffset) != 0) = true) := by simp [hs]
    by_cases hc : (state.readU64 input == 2) = true <;>
    by_cases h1 : (state.readU64 after1 == 24) = true <;>
    by_cases h2 : (state.readU8 (Input.firstAccount input) == ABI.nonDupMarker) = true <;>
    by_cases h3 : (state.readU8 authority == ABI.nonDupMarker) = true <;>
    by_cases h4 : (state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) != 0) = true <;>
    by_cases h5 : (state.readU8 (authority + ABI.accIsSignerOffset) != 0) = true <;>
      (try simp [step, hc, h1, h2, h3, h4, h5, hs', SolanaM.runEntry] at accepted) <;> (try exact absurd accepted.1 (by decide)) <;> (try simp [hs'] at h5)
