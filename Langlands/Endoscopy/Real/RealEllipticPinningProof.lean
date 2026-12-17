import Langlands.Endoscopy.Real.RealEllipticPinningStatement

/-! # Reciprocal matrix entries at a simple wall in type D -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticFiltration

/-- The negative simple coordinate of `A * Q * A` is reciprocal to the
positive simple coordinate of `A`. -/
theorem realEllipticPinning : RealEllipticPinningStatement := by
  intro m a ha A Q hA hQ hB
  rw [← gap] at ha
  have hc : 0 < grade (col a) := by
    simp only [col, EllipticFiltration.grade, EllipticWord.level]
    omega
  -- The transposition of the opposite axes acts in nonpositive grades.
  have wall (j : Index m) (hj : grade (col a) ≤ grade j) :
      switch a j = Equiv.swap (row a) (col a) j := by
    have hr : j ≠ (row a).swap := by
      intro e
      rw [e, grade_swap] at hj
      omega
    have hc' : j ≠ (col a).swap := by
      intro e
      rw [e, grade_swap] at hj
      omega
    rw [switch, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hr hc']
  -- In the low grades, column `col a` of `Q * A` is supported at `row a`.
  have vanish (k : Index m) (hk : grade k ≤ grade (col a)) (hne : k ≠ row a) :
      (Q * A) k (col a) = 0 := by
    obtain ⟨j, rfl⟩ := (switch a).surjective k
    have hj : j ≠ col a := by
      intro e
      apply hne
      rw [e, wall _ le_rfl, Equiv.swap_apply_right]
    have hle : grade j ≤ grade (col a) := by
      by_contra! h
      have hr : j ≠ row a := by
        intro e
        rw [e] at h
        omega
      rw [wall j h.le, Equiv.swap_apply_of_ne_of_ne hr hj] at hk
      omega
    have hz := hA j (col a) (by omega)
    rw [Matrix.sub_apply, Matrix.one_apply_ne hj, sub_zero] at hz
    obtain ⟨s, hs⟩ := hQ
    simp [Matrix.mul_apply, hs, ite_mul, hz]
  have entry (i : Index m) (hi : grade i ≤ grade (col a)) :
      (A * Q * A) i (col a) = A i (row a) * (Q * A) (row a) (col a) := by
    rw [mul_assoc, Matrix.mul_apply]
    apply Finset.sum_eq_single_of_mem (row a) (Finset.mem_univ _)
    intro k _ hk
    by_cases h : grade k ≤ grade (col a)
    · rw [vanish k h hk, mul_zero]
    · rw [hA.weak i k (by omega), zero_mul]
  have hrr : A (row a) (row a) = 1 := by
    simpa [sub_eq_zero] using hA (row a) (row a) (by omega)
  rw [entry (row a) (by omega), hrr, one_mul, mul_comm, ← entry (col a) le_rfl]
  exact hB.diagonal _

end Langlands.Endoscopy.Real
