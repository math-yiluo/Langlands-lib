import Langlands.Group.GL.Transvection
import Langlands.Representation.Archimedean.ComplexUnitaryCompactChart

/-! # The Iwasawa factors of the complex rank-one chart -/

noncomputable section

open scoped Matrix
open Langlands.Archimedean
open Langlands.Archimedean.ComplexUnitary
open Langlands.GeneralLinear

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

private theorem chartRadius_ne_zero (z : ℂ) : (chartRadius z : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (chartRadius_pos z).ne'

/-- The positive diagonal factor of the complex rank-one chart. -/
def chartDiagonal (z : ℂ) : Langlands.GeneralLinear 2 ℂ :=
  Iwasawa.diagonalUnits ![(Units.mk0 _ (chartRadius_ne_zero z))⁻¹,
    Units.mk0 _ (chartRadius_ne_zero z)]

/-- The transvection in the upper triangular factor, after its diagonal. -/
def chartTransvection (z : ℂ) : Langlands.GeneralLinear 2 ℂ :=
  Langlands.GeneralLinear.transvectionUnit 0 1 (by decide) (starRingEnd ℂ z)

/-- The diagonal unitary sign accounting for the determinant of the permutation. -/
def chartSign : Langlands.GeneralLinear 2 ℂ :=
  Iwasawa.diagonalUnits ![-1, 1]

/-- The noncompact chart is the product of its positive diagonal, upper transvection,
and signed unitary factors. -/
theorem wn_eq_iwasawa (z : ℂ) :
    ComplexGLTwoNoncompact.wn z =
      chartDiagonal z * (chartTransvection z * (chartSign * Unitary.toUnits (chartCompact z))) := by
  have hr := chartRadius_ne_zero z
  have hs : (chartRadius z : ℂ) ^ 2 = 1 + (‖z‖ : ℂ) ^ 2 := by
    exact_mod_cast chartRadius_sq z
  have hnorm : 1 + (starRingEnd ℂ z) * z = (chartRadius z : ℂ) ^ 2 := by
    rw [Complex.conj_mul', hs]
  apply Units.ext
  rw [ComplexGLTwoNoncompact.wn_val]
  simp only [Units.val_mul, chartDiagonal, chartSign, Iwasawa.diagonalUnits_val,
    chartTransvection, transvectionUnit, Unitary.val_toUnits_apply,
    chartCompact_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection,
      Matrix.one_apply, Matrix.single_apply, hr] <;>
    field_simp [hr] <;> ring_nf
  exact hnorm.symm

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
