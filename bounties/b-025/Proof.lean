import Poc.Amm


open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    have hpool : (addLiq p a0 a1).1 =
        { p with r0 := a0, r1 := a1, shares := Nat.sqrt (a0 * a1) } := by
      simp [addLiq, hs, hr0, hr1]
    have hmint : (addLiq p a0 a1).2 = Nat.sqrt (a0 * a1) := by
      simp [addLiq, hs]
    rw [hpool, hmint]
    by_cases hm : Nat.sqrt (a0 * a1) = 0
    · simp [removeLiq, hm]
    · have hpos : 0 < Nat.sqrt (a0 * a1) := Nat.pos_of_ne_zero hm
      constructor
      · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 /
            Nat.sqrt (a0 * a1) ≤ a0
        rw [Nat.min_self, Nat.mul_div_cancel_left a0 hpos]
        exact Nat.le_refl a0
      · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 /
            Nat.sqrt (a0 * a1) ≤ a1
        rw [Nat.min_self, Nat.mul_div_cancel_left a1 hpos]
        exact Nat.le_refl a1
  · generalize hm_def : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hpool : (addLiq p a0 a1).1 =
        { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m } := by
      simp [addLiq, hs, hm_def]
    have hmint : (addLiq p a0 a1).2 = m := by
      simp [addLiq, hs, hm_def]
    rw [hpool, hmint]
    have hm0 : m ≤ a0 * p.shares / p.r0 := hm_def ▸ Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := hm_def ▸ Nat.min_le_right _ _
    have key : ∀ (a r : Nat), m ≤ a * p.shares / r → m * r ≤ a * p.shares := by
      intro a r h
      rcases Nat.eq_zero_or_pos r with hr | hr
      · simp [hr] at h
        simp [h]
      · exact (Nat.le_div_iff_mul_le hr).mp h
    have hk0 := key a0 p.r0 hm0
    have hk1 := key a1 p.r1 hm1
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      have hcomm : a0 * p.shares = p.shares * a0 := Nat.mul_comm a0 p.shares
      omega
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_add, Nat.add_mul]
      have hcomm : a1 * p.shares = p.shares * a1 := Nat.mul_comm a1 p.shares
      omega
