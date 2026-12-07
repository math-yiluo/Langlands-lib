import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentGeometry
import Langlands.Representation.Archimedean.RealBlockRotation
import Langlands.Representation.Archimedean.RealSwapLandingRankOne
import Langlands.Representation.Archimedean.ComplexUnitaryCompactChart

/-!
# Compact charts for adjacent singleton swaps

The real chart uses the block rotation with cotangent coordinate.
The complex chart uses the embedded determinant-one unitary matrix
obtained by dividing the bottom row by its Euclidean norm.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open RealSwapLandingRankOne (cotan)
open ComplexUnitary (chartCompact chartRadius chartRadius_pos)

variable {n : ℕ} {i j : Fin n}

/-- In the cotangent coordinate the compact factor is the adjacent block rotation. -/
theorem adjacentSignedChart_real_factor (hij : (j : ℕ) = (i : ℕ) + 1)
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    let r := Units.mk0 (Real.sin θ)⁻¹ (inv_ne_zero hθ)
    adjacentSignedChart ℝ i j (by omega) (cotan θ) =
      Matrix.GeneralLinearGroup.transvection i j (by omega) (-cotan θ / (r : ℝ) ^ 2) *
        (Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j r⁻¹ r) *
          blockRotation n i θ) := by
  let r := Units.mk0 (Real.sin θ)⁻¹ (inv_ne_zero hθ)
  have hp : (i : ℕ) + 1 < n := hij ▸ j.isLt
  have hne : i ≠ j := by omega
  have hrv : (r : ℝ) = (Real.sin θ)⁻¹ := rfl
  have hc : cotan θ / (r : ℝ) = Real.cos θ := by
    rw [cotan, hrv]
    field_simp
  have hs : (1 : ℝ) / (r : ℝ) = Real.sin θ := by simp [hrv]
  have hsn : (-1 : ℝ) / (r : ℝ) = -Real.sin θ := by rw [neg_div, hs]
  refine adjacentSignedChart_factor ℝ hne (cotan θ) (cotan θ) r ?_
    (blockRotation n i θ) ?_ ?_ ?_
  · rw [hrv, cotan]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · intro b
    rw [RealBlockRotation.blockRotation_apply hp, hc, hsn]
    simp only [← hij, ← Fin.ext_iff]
    by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all [eq_comm]
  · intro b
    rw [RealBlockRotation.blockRotation_apply hp, hs, hc]
    simp only [← hij, ← Fin.ext_iff]
    by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all [eq_comm]
  · intro a hai haj b
    rw [RealBlockRotation.blockRotation_apply hp, Matrix.one_apply]
    simp [← hij, ← Fin.ext_iff, hai, haj]

/-- The unit associated to the positive norm of the complex chart's bottom row. -/
def complexChartRadiusUnit (z : ℂ) : ℂˣ :=
  Units.mk0 (chartRadius z : ℂ) (Complex.ofReal_ne_zero.mpr (chartRadius_pos z).ne')

/-- In the complex coordinate the compact factor is the embedded unitary chart. -/
theorem adjacentSignedChart_complex_factor (hij : (j : ℕ) = (i : ℕ) + 1)
    (hp : (i : ℕ) + 2 ≤ n) (z : ℂ) :
    let r := complexChartRadiusUnit z
    adjacentSignedChart ℂ i j (by omega) z =
      Matrix.GeneralLinearGroup.transvection i j (by omega) (-(starRingEnd ℂ z) / (r : ℂ) ^ 2) *
        (Iwasawa.diagonalUnits (adjacentDiagonal ℂ i j r⁻¹ r) *
          Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z))) := by
  let r := complexChartRadiusUnit z
  have hne : i ≠ j := by omega
  have h0 : ComplexBlock.pos i hp 0 = i := by
    apply Fin.ext
    simp [ComplexBlock.pos_val]
  have h1 : ComplexBlock.pos i hp 1 = j := by
    apply Fin.ext
    simpa [ComplexBlock.pos_val] using hij.symm
  have hr : (chartRadius z : ℂ) ^ 2 = 1 + starRingEnd ℂ z * z := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ComplexUnitary.chartRadius_sq,
      ComplexUnitary.chartNormSq, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]
  refine adjacentSignedChart_factor ℂ hne z (starRingEnd ℂ z) r hr
    (Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z))) ?_ ?_ ?_
  · intro b
    change ComplexBlock.blockMat i hp (chartCompact z) i b = _
    rcases ComplexBlock.mem_range_or i hp b with ⟨l, rfl⟩ | hb
    · have hentry := ComplexBlock.blockMat_apply_pos i hp (chartCompact z) 0 l
      rw [h0] at hentry
      rw [hentry, ComplexUnitary.chartCompact_val]
      rcases ComplexBlock.fin_two_cases l with rfl | rfl <;>
        simp [h0, h1, hne.symm, r, complexChartRadiusUnit]
    · rw [ComplexBlock.blockMat_apply_right _ _ _ _ hb, Matrix.one_apply]
      have hbi : b ≠ i := h0 ▸ hb 0
      have hbj : b ≠ j := h1 ▸ hb 1
      simp [hbi, hbj, hbi.symm]
  · intro b
    change ComplexBlock.blockMat i hp (chartCompact z) j b = _
    rcases ComplexBlock.mem_range_or i hp b with ⟨l, rfl⟩ | hb
    · have hentry := ComplexBlock.blockMat_apply_pos i hp (chartCompact z) 1 l
      rw [h1] at hentry
      rw [hentry, ComplexUnitary.chartCompact_val]
      rcases ComplexBlock.fin_two_cases l with rfl | rfl <;>
        simp [h0, h1, hne.symm, r, complexChartRadiusUnit]
    · rw [ComplexBlock.blockMat_apply_right _ _ _ _ hb, Matrix.one_apply]
      have hbi : b ≠ i := h0 ▸ hb 0
      have hbj : b ≠ j := h1 ▸ hb 1
      simp [hbi, hbj, hbj.symm]
  · intro a hai haj b
    change ComplexBlock.blockMat i hp (chartCompact z) a b = _
    apply ComplexBlock.blockMat_apply_left
    intro l
    rcases ComplexBlock.fin_two_cases l with rfl | rfl
    · rwa [h0]
    · rwa [h1]

end Langlands.NormalizedIntertwining.Archimedean
