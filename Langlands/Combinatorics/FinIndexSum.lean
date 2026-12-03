import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring

/-! # The sum of the indices of a finite interval -/

namespace Langlands.Classification

/-- The sum `0 + 1 + ⋯ + (m - 1) = m (m - 1) / 2`, in the real numbers. -/
theorem sum_fin_val_real (m : ℕ) :
    ∑ i : Fin m, ((i : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast
    ring

end Langlands.Classification
