import Langlands.Stabilization.Descent.NonstandardBound

/-! # The scale multiplicities determine the induction integer -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard
open scoped Classical

namespace Bound

variable {ι κ : Type*} {b : ι → ℚ} {c : κ → ℚ} {n m : ℕ} {r : ℚ}

theorem TwoScales.card (h : TwoScales b n m r) (hr : 1 < r) :
    Nat.card {i // ∃ j, b j < b i} = m := by
  obtain ⟨_, a, ha, ⟨u, hu⟩, hb, hc⟩ := h
  have lt : a < r * a := by simpa using mul_lt_mul_of_pos_right hr ha
  refine Eq.trans (Nat.card_congr ((Equiv.refl ι).subtypeEquiv ?_)) hc
  intro i
  change (∃ j, b j < b i) ↔ b i = r * a
  constructor
  · rintro ⟨j, hj⟩
    exact (hb i).resolve_left fun hi => by rcases hb j with e | e <;> linarith
  · exact fun hi => ⟨u, by rw [hu, hi]; exact lt⟩

private theorem two (h : TwoScales b n m 2) (hm : 0 < m) :
    cost b = if m = 1 then (n + 1) * (2 * n + 1)
      else if m + 1 = n then 4 * n ^ 2 - 1 else 78 := by
  have small : ¬∃ i j, 2 * b i < b j := by
    obtain ⟨_, a, ha, _, hb, _⟩ := h
    rintro ⟨i, j, lt⟩
    rcases hb i with e | e <;> rcases hb j with f | f <;> linarith
  simp only [cost, h.card (by norm_num), h.1, ite_eq_right hm.ne', ite_eq_right small]

theorem Profile.cost_eq {k : Kind} (h : Profile b k) : cost b = k.cost := by
  cases k with
  | identity =>
    have h0 : IsEmpty {i // ∃ j, b j < b i} := by
      refine ⟨fun ⟨i, j, hj⟩ => ?_⟩
      exact hj.ne (h j i)
    simp [cost, Kind.cost]
  | BC n =>
    obtain ⟨_, ht⟩ := h
    simp [two ht (by decide), Kind.cost]
  | CB n =>
    obtain ⟨hn, ht⟩ := h
    rw [two ht (by omega)]
    by_cases h2 : n = 2
    · subst n
      decide
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rfl
  | F4 =>
    change TwoScales b 4 2 2 at h
    rw [two h (by decide)]
    decide
  | G2 =>
    change TwoScales b 2 1 3 at h
    have hcard := h.card (by norm_num)
    have big : ∃ i j, 2 * b i < b j := by
      obtain ⟨_, a, ha, ⟨i, hi⟩, _, hm⟩ := h
      obtain ⟨⟨j, hj⟩⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {j // b j = 3 * a} by
        rw [hm]; decide)).1
      exact ⟨i, j, by rw [hi, hj]; linarith⟩
    simp [cost, hcard, big, Kind.cost]

theorem cost_congr (e : ι ≃ κ) (hr : 0 < r) (he : ∀ i, c (e i) = r * b i) :
    cost b = cost c := by
  have hc : Nat.card {i // ∃ j, b j < b i} = Nat.card {i // ∃ j, c j < c i} := by
    refine Nat.card_congr (e.subtypeEquiv fun i => ?_)
    change (∃ j, b j < b i) ↔ ∃ j, c j < c (e i)
    rw [← e.exists_congr_right]
    simp only [he, mul_lt_mul_iff_right₀ hr]
  have ht : (∃ i j, 2 * b i < b j) ↔ ∃ i j, 2 * c i < c j := by
    constructor
    · rintro ⟨i, j, h⟩
      exact ⟨e i, e j, by rw [he, he, mul_left_comm]; exact mul_lt_mul_of_pos_left h hr⟩
    · rintro ⟨i, j, h⟩
      obtain ⟨i, rfl⟩ := e.surjective i
      obtain ⟨j, rfl⟩ := e.surjective j
      rw [he, he, mul_left_comm] at h
      exact ⟨i, j, (mul_lt_mul_iff_right₀ hr).mp h⟩
  simp only [cost, hc, Nat.card_congr e, ht]

end Bound

theorem nonstandardBound : NonstandardBoundStatement := by
  refine ⟨fun _ _ h => h.cost_eq, fun _ _ e _ hr he => Bound.cost_congr e hr he, ?_⟩
  intro F _ _ A B T L _ k d h
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨l, hl, he⟩ := h.1 i
    rw [hl.cost_eq, he]
    exact Finset.le_sup (f := fun l => d l * (k l).cost) (Finset.mem_univ l)
  · apply Finset.sup_le
    intro l _
    rcases h.2 l with hz | ⟨i, hi, he⟩
    · simp [hz]
    rw [← hi.cost_eq, ← he]
    exact Finset.le_sup (f := fun i => Bound.degree i * Bound.cost (Bound.scales T i))
      (Finset.mem_univ i)

end Langlands.Stabilization.Descent.Nonstandard
