import Langlands.Endoscopy.Real.RealEllipticAxesStatement
import Langlands.Endoscopy.Real.RealEllipticPositionStatement

/-! # Opposition on the signed vector axes in type D -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticWord EllipticFiltration EllipticAxes EllipticPosition

/-- Swapping the two axes in each selected pair contributes one transposition per pair. -/
private theorem exchange_pairs {m : ℕ} (s : Finset (Half m)) :
    ∃ w : Equiv.Perm (Index m), w.sign = (-1) ^ s.card ∧
      ∀ x, w x = if Sum.elim id id x ∈ s then x.swap else x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w, hsign, hw⟩ := ih
    refine ⟨Equiv.swap (.inl i) (.inr i) * w, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.sign_swap (by simp), hsign, Finset.card_insert_of_notMem hi,
        pow_succ']
    rintro (j | j) <;> by_cases h : j = i
    all_goals by_cases hj : j ∈ s <;> simp [hw, Equiv.swap_apply_def, h, hi, hj]

/-- A word reversing all positive coroots acts by the even exchange of signed pairs. -/
theorem realEllipticAxes : RealEllipticAxesStatement := by
  intro m n _ b hn
  let s : Finset (Half m) := if Odd m then Finset.univ else Finset.univ.erase none
  have hs : Even s.card := by
    by_cases h : Odd m
    · simp [s, h, Half]
    · simpa [s, h, Half, Finset.card_erase_of_mem] using Nat.not_odd_iff_even.mp h
  obtain ⟨w, hsign, hw⟩ := exchange_pairs s
  have hsome (i : Fin m) : some i ∈ s := by by_cases h : Odd m <;> simp [s, h]
  have hnone : none ∈ s ↔ Odd m := by by_cases h : Odd m <;> simp [s, h]
  have hmirror (x : Index m) : w x.swap = (w x).swap := by
    rcases x with i | i <;> by_cases h : i ∈ s <;> simp [hw, h]
  have hgrade (x : Index m) : grade (w x) = -grade x := by
    rw [hw]
    split
    · exact grade_swap _
    · rename_i hx
      rcases x with (_ | i) | (_ | i) <;> simp [hsome, EllipticFiltration.grade, level] at hx ⊢
  have heven : EvenSigned (w * perm b (Fin.last n)) := by
    constructor
    · intro x
      simp only [Equiv.Perm.mul_apply, perm_swap, hmirror]
    · rw [map_mul, hsign, hs.neg_one_pow, sign_perm, one_mul]
  -- The two grade reversals restore the strict inequalities on the simple edges.
  have hid : w * perm b (Fin.last n) = 1 := by
    apply heven.fixed
    apply fixed_ordinary heven
    intro a _
    simp only [Equiv.Perm.mul_apply, hgrade]
    exact neg_lt_neg (reverses b hn a)
  have hsq : w * w = 1 := by
    ext x
    rcases x with i | i <;> by_cases h : i ∈ s <;> simp [hw, h]
  rw [show perm b (Fin.last n) = w from mul_left_cancel (hid.trans hsq.symm)]
  simp [hw, hsome, hnone]

end Langlands.Endoscopy.Real
