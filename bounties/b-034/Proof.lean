import LeanGuard

open LeanGuard

namespace B034

theorem toNat_pos_of_ne_zero {b : UInt8} (h : b ≠ 0) : 1 ≤ b.toNat := by
  have h0 : b.toNat ≠ 0 := fun hz => h (UInt8.toNat_inj.mp (by simp [hz]))
  omega

theorem decCompact_canonical {b : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact b = some (n, r)) : b = encCompact n ++ r := by
  cases b with
  | nil => simp [decCompact] at h
  | cons b0 r1 =>
    by_cases h0 : b0 < 0x80
    · have hb0 : b0.toNat < 128 := h0
      simp [decCompact, h0] at h
      obtain ⟨rfl, rfl⟩ := h
      unfold encCompact
      rw [ite_eq_left hb0]
      simp
    · have hb0 : 128 ≤ b0.toNat := Nat.le_of_not_lt h0
      have hb0' : b0.toNat < 256 := UInt8.toNat_lt b0
      cases r1 with
      | nil => simp [decCompact, h0] at h
      | cons b1 r2 =>
        by_cases h1 : b1 < 0x80
        · have hb1 : b1.toNat < 128 := h1
          by_cases hb1z : b1 = 0
          · simp [decCompact, h0, hb1z] at h
          · have hb1p : 1 ≤ b1.toNat := toNat_pos_of_ne_zero hb1z
            simp [decCompact, h0, h1, hb1z] at h
            obtain ⟨rfl, rfl⟩ := h
            unfold encCompact
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            have e1 : (b0.toNat - 128 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
            have e2 : (b0.toNat - 128 + 128 * b1.toNat) / 128 = b1.toNat := by omega
            rw [e1, e2]
            simp
        · have hb1 : 128 ≤ b1.toNat := Nat.le_of_not_lt h1
          have hb1' : b1.toNat < 256 := UInt8.toNat_lt b1
          cases r2 with
          | nil => simp [decCompact, h0, h1] at h
          | cons b2 r3 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, h0, h1, hb2] at h
            · have hb2z : b2 ≠ 0 := fun hz => hb2 (Or.inl hz)
              have hb2le : b2.toNat ≤ 3 := by
                have hng : ¬ b2.toNat > 3 := fun hg => hb2 (Or.inr hg)
                omega
              have hb2p : 1 ≤ b2.toNat := toNat_pos_of_ne_zero hb2z
              simp [decCompact, h0, h1, hb2] at h
              obtain ⟨rfl, rfl⟩ := h
              unfold encCompact
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              have e1 : (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat) % 128 + 128
                  = b0.toNat := by omega
              have e2 : (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat) / 128 % 128 + 128
                  = b1.toNat := by omega
              have e3 : (b0.toNat - 128 + 128 * (b1.toNat - 128) + 16384 * b2.toNat) / 16384
                  = b2.toNat := by omega
              rw [e1, e2, e3]
              simp

theorem takeN_eq {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  by_cases hw : w ≤ bs.length
  · rw [ite_eq_left hw] at h
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · simp
    · simp [List.length_take, hw]
  · rw [ite_eq_right hw] at h
    simp at h

theorem readLE_one {bs r : Bytes} {s : Nat} (h : readLE 1 bs = some (s, r)) :
    bs = [UInt8.ofNat s] ++ r := by
  unfold readLE at h
  cases ht : takeN 1 bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hklen⟩ := takeN_eq ht
    cases k with
    | nil => simp at hklen
    | cons x xs =>
      cases xs with
      | nil =>
        simp [decLE] at hbs ⊢
        rw [hbs]
      | cons y ys => simp at hklen

theorem map_ofNat_map_toNat (as : Bytes) :
    (as.map UInt8.toNat).map UInt8.ofNat = as := by
  induction as with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem map_ofNat_comp_toNat (as : Bytes) :
    List.map (UInt8.ofNat ∘ UInt8.toNat) as = as := by
  induction as with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem readKeys_eq : ∀ {n : Nat} {r : Bytes} {ks : List Pubkey} {rest : Bytes},
    readKeys n r = some (ks, rest) → r = ks.flatten ++ rest ∧ ks.length = n := by
  intro n
  induction n with
  | zero =>
    intro r ks rest h
    simp [readKeys] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro r ks rest h
    cases ht : takeN 32 r with
    | none => simp [readKeys, ht] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      cases hk : readKeys n r1 with
      | none => simp [readKeys, ht, hk] at h
      | some p2 =>
        obtain ⟨ks', rest'⟩ := p2
        simp [readKeys, ht, hk] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hr, hklen⟩ := takeN_eq ht
        obtain ⟨hr1, hkslen⟩ := ih hk
        constructor
        · rw [hr, hr1]
          simp [List.append_assoc]
        · simp [hkslen]

def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
    ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

theorem readIx_eq {r : Bytes} {ix : CIx} {rest : Bytes}
    (h : readIx r = some (ix, rest)) : r = encIx ix ++ rest := by
  cases h1 : readLE 1 r with
  | none => simp [readIx, h1] at h
  | some p1 =>
    obtain ⟨prog, r1⟩ := p1
    cases h2 : decCompact r1 with
    | none => simp [readIx, h1, h2] at h
    | some p2 =>
      obtain ⟨na, r2⟩ := p2
      cases h3 : takeN na r2 with
      | none => simp [readIx, h1, h2, h3] at h
      | some p3 =>
        obtain ⟨as, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [readIx, h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nd, r4⟩ := p4
          cases h5 : takeN nd r4 with
          | none => simp [readIx, h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨d, r5⟩ := p5
            simp [readIx, h1, h2, h3, h4, h5] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := readLE_one h1
            have e2 := decCompact_canonical h2
            obtain ⟨e3, haslen⟩ := takeN_eq h3
            have e4 := decCompact_canonical h4
            obtain ⟨e5, hdlen⟩ := takeN_eq h5
            rw [e1, e2, e3, e4, e5]
            simp [encIx, map_ofNat_comp_toNat, haslen, hdlen, List.append_assoc]

theorem readIxs_eq : ∀ {n : Nat} {r : Bytes} {ixs : List CIx} {rest : Bytes},
    readIxs n r = some (ixs, rest) →
    r = ixs.flatMap encIx ++ rest ∧ ixs.length = n := by
  intro n
  induction n with
  | zero =>
    intro r ixs rest h
    simp [readIxs] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro r ixs rest h
    cases h1 : readIx r with
    | none => simp [readIxs, h1] at h
    | some p1 =>
      obtain ⟨ix, r1⟩ := p1
      cases h2 : readIxs n r1 with
      | none => simp [readIxs, h1, h2] at h
      | some p2 =>
        obtain ⟨ixs', rest'⟩ := p2
        simp [readIxs, h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := readIx_eq h1
        obtain ⟨e2, hlen⟩ := ih h2
        constructor
        · rw [e1, e2]
          simp [List.append_assoc]
        · simp [hlen]

def encBody (header : Header) (keys : List Pubkey) (bh : Bytes) (ixs : List CIx) : Bytes :=
  [UInt8.ofNat header.numSig, UInt8.ofNat header.numROSigned,
    UInt8.ofNat header.numROUnsigned] ++
    encCompact keys.length ++ keys.flatten ++ bh ++
    encCompact ixs.length ++ ixs.flatMap encIx

theorem decodeBody_eq {r : Bytes} {header : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx} {rest : Bytes}
    (h : decodeBody r = some (header, keys, bh, ixs, rest)) :
    r = encBody header keys bh ixs ++ rest := by
  cases h1 : readLE 1 r with
  | none => simp [decodeBody, h1] at h
  | some p1 =>
    obtain ⟨s, r1⟩ := p1
    cases h2 : readLE 1 r1 with
    | none => simp [decodeBody, h1, h2] at h
    | some p2 =>
      obtain ⟨ros, r2⟩ := p2
      cases h3 : readLE 1 r2 with
      | none => simp [decodeBody, h1, h2, h3] at h
      | some p3 =>
        obtain ⟨rou, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [decodeBody, h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nk, r4⟩ := p4
          cases h5 : readKeys nk r4 with
          | none => simp [decodeBody, h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨ks, r5⟩ := p5
            cases h6 : takeN 32 r5 with
            | none => simp [decodeBody, h1, h2, h3, h4, h5, h6] at h
            | some p6 =>
              obtain ⟨bh', r6⟩ := p6
              cases h7 : decCompact r6 with
              | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7] at h
              | some p7 =>
                obtain ⟨ni, r7⟩ := p7
                cases h8 : readIxs ni r7 with
                | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                | some p8 =>
                  obtain ⟨ixs', r8⟩ := p8
                  simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have e1 := readLE_one h1
                  have e2 := readLE_one h2
                  have e3 := readLE_one h3
                  have e4 := decCompact_canonical h4
                  obtain ⟨e5, hkslen⟩ := readKeys_eq h5
                  obtain ⟨e6, -⟩ := takeN_eq h6
                  have e7 := decCompact_canonical h7
                  obtain ⟨e8, hixslen⟩ := readIxs_eq h8
                  rw [e1, e2, e3, e4, e5, e6, e7, e8]
                  simp [encBody, hkslen, hixslen, List.append_assoc]


def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++
    encBody m.header m.keys m.blockhash m.ixs ++
    (if m.versioned then [0] else [])

theorem lookupsTail_eq {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  cases hdc : decCompact r with
  | none => simp [lookupsTail, hdc] at h
  | some p =>
    obtain ⟨n, r'⟩ := p
    cases n with
    | zero =>
      cases r' with
      | nil =>
        have e := decCompact_canonical hdc
        simp [encCompact] at e
        exact e
      | cons x xs => simp [lookupsTail, hdc] at h
    | succ n => simp [lookupsTail, hdc] at h

theorem decodeMessage_eq {b : Bytes} {m : Msg} (h : decodeMessage b = .ok m) :
    b = encMsg m := by
  cases b with
  | nil =>
    exfalso
    have h' : (Except.error Reason.malformed : Except Reason Msg) = Except.ok m := by
      unfold decodeMessage at h
      exact h
    simp at h'
  | cons b0 r0 =>
    by_cases h0 : b0 < 0x80
    · cases hd : decodeBody (b0 :: r0) with
      | none =>
        exfalso
        have h' : (Except.error Reason.malformed : Except Reason Msg) = Except.ok m := by
          unfold decodeMessage at h
          simp [h0, need, hd] at h
          exact h
        simp at h'
      | some p =>
        obtain ⟨header, keys, bh, ixs, rest⟩ := p
        by_cases hr : rest = []
        · subst hr
          have h' : (Except.ok ({ versioned := false, header := header, keys := keys, blockhash := bh, ixs := ixs } : Msg) : Except Reason Msg) = Except.ok m := by
            unfold decodeMessage at h
            simp [h0, need, hd] at h
            exact h
          have hm := Except.ok.inj h'
          rw [← hm]
          have e := decodeBody_eq hd
          simp [encMsg] at e ⊢
          exact e
        · exfalso
          have h' : (Except.error Reason.malformed : Except Reason Msg) = Except.ok m := by
            unfold decodeMessage at h
            simp [h0, need, hd] at h
            simp only [bind, Except.bind] at h
            simp [hr] at h
            exact h
          simp at h'
    · by_cases h80 : b0 = 0x80
      · subst h80
        have h0' : ¬ (0x80 : UInt8) < 0x80 := by decide
        cases hd : decodeBody r0 with
        | none =>
          exfalso
          have h' : (Except.error Reason.malformed : Except Reason Msg) = Except.ok m := by
            unfold decodeMessage at h
            simp [h0', need, hd] at h
            exact h
          simp at h'
        | some p =>
          obtain ⟨header, keys, bh, ixs, rest⟩ := p
          cases ht : lookupsTail rest with
          | error e =>
            exfalso
            have h' : (Except.error e : Except Reason Msg) = Except.ok m := by
              unfold decodeMessage at h
              simp [h0', need, hd] at h
              simp only [bind, Except.bind] at h
              simp [ht] at h
              exact h
            simp at h'
          | ok u =>
            have hrest : rest = [0] := lookupsTail_eq ht
            subst hrest
            have h' : (Except.ok ({ versioned := true, header := header, keys := keys, blockhash := bh, ixs := ixs } : Msg) : Except Reason Msg) = Except.ok m := by
              unfold decodeMessage at h
              simp [h0', need, hd] at h
              exact h
            have hm := Except.ok.inj h'
            rw [← hm]
            have e := decodeBody_eq hd
            simp [encMsg, e]
      · exfalso
        have h' : (Except.error Reason.unsupportedVersion : Except Reason Msg) =
            Except.ok m := by
          unfold decodeMessage at h
          simp [h0, h80] at h
          exact h
        simp at h'

theorem decodeTx_eq {b : Bytes} {m : Msg} (h : decodeTx b = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  cases h1 : decCompact b with
  | none =>
    exfalso
    have h' : (Except.error Reason.malformed : Except Reason Msg) = Except.ok m := by
      unfold decodeTx at h
      simp only [need, h1, bind, Except.bind] at h
      exact h
    simp at h'
  | some p1 =>
    obtain ⟨ns, r1⟩ := p1
    cases h2 : takeN (64 * ns) r1 with
    | none =>
      exfalso
      have h' : (Except.error Reason.malformed : Except Reason Msg) = Except.ok m := by
        unfold decodeTx at h
        simp only [need, h1, h2, bind, Except.bind] at h
        exact h
      simp at h'
    | some p2 =>
      obtain ⟨sigs, r2⟩ := p2
      cases h3 : decodeMessage r2 with
      | error e =>
        exfalso
        have h' : (Except.error e : Except Reason Msg) = Except.ok m := by
          unfold decodeTx at h
          simp only [need, h1, h2, h3, bind, Except.bind] at h
          exact h
        simp at h'
      | ok m' =>
        by_cases hns : ns = m'.header.numSig
        · have h' : (Except.ok m' : Except Reason Msg) = Except.ok m := by
            unfold decodeTx at h
            simp only [need, h1, h2, h3, bind, Except.bind] at h
            simp [hns] at h
            exact h
          have hm : m' = m := Except.ok.inj h'
          subst hm
          refine ⟨sigs, ?_, ?_⟩
          · obtain ⟨-, hlen⟩ := takeN_eq h2
            rw [hlen, hns]
          · have e1 := decCompact_canonical h1
            obtain ⟨e2, -⟩ := takeN_eq h2
            have e3 := decodeMessage_eq h3
            rw [e1, e2, e3, hns]
            simp [List.append_assoc]
        · exfalso
          have h' : (Except.error Reason.signatureCount : Except Reason Msg) =
              Except.ok m := by
            unfold decodeTx at h
            simp only [need, h1, h2, h3, bind, Except.bind] at h
            simp [hns] at h
          simp at h'


end B034

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hslen, hb⟩ := B034.decodeTx_eq h
  obtain ⟨sigs', hs'len, hb'⟩ := B034.decodeTx_eq h'
  exact ⟨sigs, sigs', B034.encMsg m, hslen, hs'len, hb, hb'⟩
