import Langlands.Endoscopy.Real.RealEllipticCornerStatement

/-! # The extreme entry of a power in the paired grading -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal hiding matrix
open EllipticFiltration EllipticKilling EllipticPosition EllipticSpin EllipticWord

namespace EllipticCorner

variable {m : ℕ} {T : Mat m} {u : ℂ}

/-- Reflection exchanges the ends of an entry and contributes one minus sign per factor. -/
private theorem reflect_power (Z : algebra m) (n : ℕ) (i j : Index m) :
    (matrix Z ^ n) i j = (-1 : ℂ)^n * (matrix Z ^ n) j.swap i.swap := by
  induction n generalizing i j with
  | zero =>
    have h : j.swap = i.swap ↔ i = j := by
      constructor
      · intro e; simpa using congrArg Sum.swap e.symm
      · rintro rfl; rfl
    simp only [pow_zero, Matrix.one_apply, one_mul, h]
  | succ n ih =>
    conv_lhs => rw [pow_succ', Matrix.mul_apply]
    rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun k => ?_
    change matrix Z i k * (matrix Z ^ n) k j =
      (-1 : ℂ)^n * (-1) * ((matrix Z ^ n) j.swap k.swap * matrix Z k.swap i.swap)
    rw [skew_entry Z i k, ih k j]
    ring

/-- A one-grade descent from a positive axis is a designated simple entry,
including both choices of the middle axis. -/
private theorem simple_step
    (hs : ∀ a : Upper m, EllipticWord.height m (coroot a) = 1 → T (row a) (col a) = u)
    (j : Fin m) (i : Index m) (hi : grade i = m - (j.val : ℤ) - 1) :
    T i (.inl (some j)) = u := by
  obtain ⟨a, hr, hc⟩ : ∃ a : Upper m, row a = i ∧ col a = .inl (some j) := by
    rcases i with (_ | k) | (_ | k)
    · exact ⟨(.inr j, false), rfl, rfl⟩
    · simp only [EllipticFiltration.grade, level] at hi
      exact ⟨(.inl ⟨(j,k), show j < k by omega⟩, false), rfl, rfl⟩
    · exact ⟨(.inr j, true), rfl, rfl⟩
    · simp only [EllipticFiltration.grade, level] at hi
      omega
  rw [← hr, ← hc]
  apply hs
  rw [← gap, hr, hc, hi]
  simp only [EllipticFiltration.grade, level]
  omega

variable [NeZero m]

private theorem grade_highest : grade (highest m) = m := by
  simp [EllipticFiltration.grade, highest, level]

/-- The part of the highest column at the lowest grade reachable in `n ≤ m` steps. -/
private theorem descending_entry (hb : AtLeast grade (-1) T)
    (hs : ∀ a : Upper m, EllipticWord.height m (coroot a) = 1 → T (row a) (col a) = u)
    (n : ℕ) (hn : n ≤ m) (i : Index m) (hi : grade i = m - (n : ℤ)) :
    (T ^ n) i (highest m) = u ^ n := by
  induction n generalizing i with
  | zero =>
    have e : i = highest m := grade_eq i 0 (by simpa using hi)
    simp [e]
  | succ n ih =>
    let j : Fin m := ⟨n, hn⟩
    have hj : grade (.inl (some j) : Index m) = m - (n : ℤ) := rfl
    rw [pow_succ', Matrix.mul_apply,
      Finset.sum_eq_single_of_mem (.inl (some j)) (Finset.mem_univ _)]
    · rw [simple_step hs j i (by change grade i = m - (n : ℤ) - 1; omega),
        ih (by omega) _ hj, pow_succ']
    intro k _ hne
    have hk : grade k ≠ m - (n : ℤ) := fun e => hne (grade_eq k j e)
    rcases lt_or_gt_of_ne hk with h | h
    · rw [bounded_pow hb n k (highest m) (by rw [grade_highest]; omega), mul_zero]
    · rw [hb i k (by omega), zero_mul]

end EllipticCorner

open EllipticCorner

/-- The two middle axes contribute equally to the first possible extreme entry. -/
theorem realEllipticCorner : RealEllipticCornerStatement := by
  intro m hm Z hb hs
  let u : ℂ := (4 * (m : ℂ))⁻¹
  have mid (i : Index m) (hi : grade i = 0) :
      (matrix Z ^ m) (highest m).swap i * (matrix Z ^ m) i (highest m) =
        (-1 : ℂ)^m * u^m * u^m := by
    rw [reflect_power Z m (highest m).swap i, Sum.swap_swap,
      descending_entry hb hs m le_rfl i.swap (by rw [grade_swap, hi]; omega),
      descending_entry hb hs m le_rfl i (by omega)]
  rw [two_mul, pow_add, Matrix.mul_apply,
    Finset.sum_eq_add_of_mem (.inl none : Index m) (.inr none)
      (Finset.mem_univ _) (Finset.mem_univ _) (by simp)]
  · rw [mid _ rfl, mid _ (by simp [EllipticFiltration.grade, level]), two_mul, pow_add]
    dsimp only [u]
    ring
  rintro k _ ⟨hl, hr⟩
  have hk : grade k ≠ 0 := by
    intro e
    exact (middle_pair e (show grade (.inl none : Index m) = 0 from rfl)).elim
      (fun h => hl h.symm) (fun h => hr h.symm)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [bounded_pow hb m k (highest m) (by rw [grade_highest]; omega), mul_zero]
  · rw [bounded_pow hb m (highest m).swap k (by rw [grade_swap, grade_highest]; omega), zero_mul]

end Langlands.Endoscopy.Real
