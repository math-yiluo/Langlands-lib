import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The transverse coordinate and the measure for a join of intervals -/

noncomputable section

open MeasureTheory
open scoped Matrix

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

/-- The two rows form the length-weighted common centre and the difference
of the centres. -/
def intervalCentreChange (m n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(m : ℝ) / ((m + n : ℕ) : ℝ), (n : ℝ) / ((m + n : ℕ) : ℝ); 1, -1]

theorem intervalCentreChange_apply_zero (m n : ℕ) (x : Fin 2 → ℝ) :
    (intervalCentreChange m n *ᵥ x) 0 = ((m : ℝ) * x 0 + (n : ℝ) * x 1) / ((m + n : ℕ) : ℝ) := by
  simp [intervalCentreChange, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_div, div_mul_eq_mul_div]

theorem intervalCentreChange_apply_one (m n : ℕ) (x : Fin 2 → ℝ) :
    (intervalCentreChange m n *ᵥ x) 1 = x 0 - x 1 := by
  simp [intervalCentreChange, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The coordinate normal to the join plane and the weighted common centre
have product Lebesgue measure in the original two centre coordinates. -/
theorem measurePreserving_intervalCentreChange (m n : ℕ) (h : 0 < m + n) :
    MeasurePreserving (fun x : Fin 2 → ℝ => intervalCentreChange m n *ᵥ x) volume volume := by
  have hden : (((m + n : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast h.ne'
  have hdet : (intervalCentreChange m n).det = -1 := by
    rw [intervalCentreChange, Matrix.det_fin_two_of]
    field_simp
    push_cast
    ring
  have he : (fun x : Fin 2 → ℝ => intervalCentreChange m n *ᵥ x) =
      ⇑(Matrix.toLin' (intervalCentreChange m n)) := by
    funext x
    simp [Matrix.toLin'_apply]
  rw [he]
  refine ⟨(Matrix.toLin' (intervalCentreChange m n)).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (hdet.trans_ne (by norm_num)), hdet]
  simp

/-- The common centre contributes the sum of the two rank-weighted terms.
The central equation therefore places no constraint on the transverse
coordinate when the two intervals have the same block rank. -/
theorem intervalCentreChange_weighted (m n : ℕ) (h : 0 < m + n) (d : ℝ) (x : Fin 2 → ℝ) :
    ((m + n : ℕ) : ℝ) * d * (intervalCentreChange m n *ᵥ x) 0 =
      (m : ℝ) * d * x 0 + (n : ℝ) * d * x 1 := by
  have hden : (((m + n : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast h.ne'
  rw [intervalCentreChange_apply_zero]
  field_simp

end Langlands.Global.GeneralLinearResidual
