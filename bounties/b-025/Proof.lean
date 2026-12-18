import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, removeLiq, hs, hr0, hr1, ↓reduceIte, Nat.zero_add,
      Nat.min_self]
    constructor
    · apply Nat.div_le_of_le_mul
      omega
    · apply Nat.div_le_of_le_mul
      omega
  · have hS : 0 < p.shares := Nat.pos_of_ne_zero hs
    obtain ⟨m, hm⟩ : ∃ m, m = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := ⟨_, rfl⟩
    have hm0 : m ≤ a0 * p.shares / p.r0 := by rw [hm]; exact Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := by rw [hm]; exact Nat.min_le_right _ _
    have key0 : m * p.r0 ≤ a0 * p.shares := by
      by_cases hr : p.r0 = 0
      · simp [hr] at hm0 ⊢
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp hm0
    have key1 : m * p.r1 ≤ a1 * p.shares := by
      by_cases hr : p.r1 = 0
      · simp [hr] at hm1 ⊢
      · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hr)).mp hm1
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    have hadd : addLiq p a0 a1 =
        ({ p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m }, m) := by
      simp [addLiq, hs, ← hm]
    rw [hadd]
    simp only [removeLiq, hmin]
    constructor
    · apply Nat.div_le_of_le_mul
      have h : m * (p.r0 + a0) ≤ a0 * (p.shares + m) := by
        rw [Nat.mul_add, Nat.mul_add]
        have h2 : m * a0 = a0 * m := Nat.mul_comm _ _
        omega
      calc m * (p.r0 + a0) ≤ a0 * (p.shares + m) := h
        _ = (p.shares + m) * a0 := Nat.mul_comm _ _
    · apply Nat.div_le_of_le_mul
      have h : m * (p.r1 + a1) ≤ a1 * (p.shares + m) := by
        rw [Nat.mul_add, Nat.mul_add]
        have h2 : m * a1 = a1 * m := Nat.mul_comm _ _
        omega
      calc m * (p.r1 + a1) ≤ a1 * (p.shares + m) := h
        _ = (p.shares + m) * a1 := Nat.mul_comm _ _
