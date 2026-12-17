import Langlands.Endoscopy.Weighted.CentralProjection.GLTwoObstruction

/-! # The trace obstruction in split GL₂ -/

namespace Langlands.Endoscopy.Weighted.CentralProjection

open IntegralMatrixReduction ValuativeRel

universe u

theorem glTwoObstruction : GLTwoObstructionStatement.{u} := by
  intro F _ _ π htwo hpos hsmall D Y
  have h2 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at htwo
    exact zero_ne_one htwo
  have hone : (1 : F) ≠ -1 := by
    intro h
    apply h2
    rw [← one_add_one_eq_two]
    exact eq_neg_iff_add_eq_zero.mp h
  have htr : Y.trace = 2 * π⁻¹ := by
    simp [Y, D, Matrix.trace, Fin.sum_univ_two]
    ring
  have hlarge : 1 < valuation F Y.trace := by
    rw [htr, map_mul, htwo, one_mul, map_inv₀]
    exact one_lt_inv₀ hpos |>.mpr hsmall
  have hi : IsIntegralMatrix D := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [D]
  refine ⟨?_, ?_, ?_, ?_, hlarge, ?_, hi, ?_⟩
  · simpa [Y, D] using hone
  · simpa [D] using hone
  · simp [D, Matrix.trace, Fin.sum_univ_two]
  · rw [htr, mul_div_cancel_left₀ _ h2]
    exact add_sub_cancel_left _ _
  · intro g hint
    have h := hint.trace
    rw [Matrix.trace_units_conj'] at h
    exact hlarge.not_ge h
  · intro g hg hg'
    exact (hg'.mul hi).mul hg

end Langlands.Endoscopy.Weighted.CentralProjection
