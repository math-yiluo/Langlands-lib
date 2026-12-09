import Langlands.Covering.KazhdanPatterson.KPComplexPolarCoordinates
import Langlands.Group.GL.Transvection
import Langlands.Representation.Archimedean.ComplexSwapJacquetDecay

/-! # The disk coordinate of the complex rank-one Iwasawa decomposition -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.GeneralLinear
open Metric Set
open scoped ComplexConjugate Matrix Matrix.Norms.Operator Manifold

/-- The disk coordinate matrix, with determinant one on the closed unit disk. -/
def complexDiskMatrix (y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt (1 - Complex.normSq y) : ℂ), -y;
    conj y, (Real.sqrt (1 - Complex.normSq y) : ℂ)]

private theorem complexDiskMatrix_det (y : ℂ) :
    (complexDiskMatrix y).det =
      ((Real.sqrt (1 - Complex.normSq y) ^ 2 + Complex.normSq y : ℝ) : ℂ) := by
  rw [complexDiskMatrix, Matrix.det_fin_two_of, Complex.ofReal_add, Complex.ofReal_pow]
  rw [pow_two, neg_mul, sub_neg_eq_add, Complex.mul_conj]

private theorem complexDiskMatrix_det_ne_zero (y : ℂ) : (complexDiskMatrix y).det ≠ 0 := by
  rw [complexDiskMatrix_det, Complex.ofReal_ne_zero]
  by_cases hy : Complex.normSq y ≤ 1
  · rw [Real.sq_sqrt (sub_nonneg.mpr hy)]
    linarith
  · have hpos : 0 < Complex.normSq y := by linarith
    positivity

/-- The disk matrix as an element of `GL₂(ℂ)`. -/
def complexDiskCompact (y : ℂ) : GeneralLinear 2 ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (complexDiskMatrix y) (complexDiskMatrix_det_ne_zero y)

theorem complexDiskCompact_val (y : ℂ) :
    (complexDiskCompact y : Matrix (Fin 2) (Fin 2) ℂ) = complexDiskMatrix y :=
  rfl

theorem complexDiskCompact_mem_unitary {y : ℂ} (hy : ‖y‖ ≤ 1) :
    complexDiskCompact y ∈ unitaryCompact ℂ 2 := by
  have hnorm : Complex.normSq y ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg y]
  have hdiag : (Real.sqrt (1 - Complex.normSq y) : ℂ) *
      (Real.sqrt (1 - Complex.normSq y) : ℂ) + y * conj y = 1 := by
    rw [← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hnorm), Complex.mul_conj,
      ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]
  have hdiag' : y * conj y + (Real.sqrt (1 - Complex.normSq y) : ℂ) *
      (Real.sqrt (1 - Complex.normSq y) : ℂ) = 1 :=
    (add_comm _ _).trans hdiag
  rw [mem_unitaryCompact_iff, complexDiskCompact_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexDiskMatrix, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm, hdiag, hdiag']

theorem continuous_complexDiskMatrix : Continuous complexDiskMatrix := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> unfold complexDiskMatrix <;> simp only [Matrix.of_apply]
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub Complex.continuous_normSq))
  · exact continuous_id.neg
  · exact Complex.continuous_conj
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub Complex.continuous_normSq))

theorem contDiffOn_complexDiskMatrix :
    ContDiffOn ℝ 2 complexDiskMatrix (closedBall 0 (1 / 2)) := by
  let e : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
    (Matrix.ofLinearEquiv ℝ).symm.toContinuousLinearEquiv
  have hnorm : ContDiff ℝ 2 Complex.normSq := by
    change ContDiff ℝ 2 (fun y : ℂ => y.re * y.re + y.im * y.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hsqrt : ContDiffOn ℝ 2 (fun y : ℂ => (Real.sqrt (1 - Complex.normSq y) : ℂ))
      (closedBall 0 (1 / 2)) := by
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((contDiff_const.sub hnorm).contDiffOn.sqrt fun y hy => ?_)
    have hy' : ‖y‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hy
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg y]
  rw [← e.comp_contDiffOn_iff]
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hsqrt
  · exact contDiff_id.neg.contDiffOn
  · exact Complex.conjCLE.contDiff.contDiffOn
  · exact hsqrt

private theorem polarDirection_norm (x : ℂ) : ‖polarPhase 1 (Complex.arg x)‖ = 1 := by
  simp [polarPhase, Complex.norm_exp, Complex.mul_re]

private theorem norm_mul_polarDirection (x : ℂ) :
    (‖x‖ : ℂ) * polarPhase 1 (Complex.arg x) = x := by
  simp [polarPhase, mul_comm Complex.I]

/-- The lower diagonal entry in the complex rank-one Iwasawa decomposition. -/
def complexPolarChartUnit (x : ℂ) : ℂˣ :=
  Units.mk0 ((Real.sqrt (1 + ‖x‖ ^ 2) : ℂ) * polarPhase 1 (Complex.arg x)) (by
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    exact Complex.exp_ne_zero _)

private theorem swap_matrix_two : Matrix.swap ℂ (0 : Fin 2) 1 = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.swap, Equiv.Perm.permMatrix]

private theorem transvection_matrix_two (x : ℂ) :
    Matrix.transvection (0 : Fin 2) 1 x = !![1, x; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection]

private theorem chartTorus_matrix_two (v : ℂˣ) :
    (Iwasawa.diagonalUnits (ComplexSwapJacquet.chartTorus (0 : Fin 2) 1 v)).val =
      !![-(v : ℂ)⁻¹, 0; 0, (v : ℂ)] := by
  rw [Iwasawa.diagonalUnits_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ComplexSwapJacquet.chartTorus]

private theorem complexPolarRankTwo (x : ℂ) :
    Matrix.GeneralLinearGroup.swap ℂ (0 : Fin 2) 1 *
      transvectionUnit (0 : Fin 2) 1 (by decide) x =
      Iwasawa.diagonalUnits (ComplexSwapJacquet.chartTorus (0 : Fin 2) 1 (complexPolarChartUnit x)) *
        transvectionUnit (0 : Fin 2) 1 (by decide) (-x) *
          complexDiskCompact (complexPolarRadius ‖x‖ • polarPhase 1 (Complex.arg x)) := by
  let ρ := ‖x‖
  let R := Real.sqrt (1 + ρ ^ 2)
  let t := R⁻¹
  let z := polarPhase 1 (Complex.arg x)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < t := inv_pos.mpr hR
  have hR₂ : R ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hRt : R * t = 1 := mul_inv_cancel₀ hR.ne'
  have hz : ‖z‖ = 1 := polarDirection_norm x
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hconj : conj z = z⁻¹ := by
    have hprod : conj z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    simpa [mul_assoc, hz₀] using congrArg (· * z⁻¹) hprod
  have hx : (ρ : ℂ) * z = x := norm_mul_polarDirection x
  have ha : Real.sqrt (1 - Complex.normSq (t • z)) = ρ * t := by
    rw [Complex.normSq_eq_norm_sq, norm_smul, hz, mul_one, Real.norm_of_nonneg ht.le]
    have he : 1 - t ^ 2 = (ρ * t) ^ 2 := by
      have h := congrArg (fun y : ℝ => y ^ 2) hRt
      rw [mul_pow, hR₂, one_pow] at h
      rw [mul_pow]
      linear_combination -h
    rw [he, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) ht.le)]
  have hRtC : (R : ℂ) * (t : ℂ) = 1 := by exact_mod_cast hRt
  have ht₂ : (t : ℂ) ^ 2 * (1 + (ρ : ℂ) ^ 2) = 1 := by
    have h := congrArg (fun y : ℝ => y ^ 2) hRt
    rw [mul_pow, hR₂, one_pow, mul_comm] at h
    exact_mod_cast h
  have hv : (complexPolarChartUnit x : ℂ) = (R : ℂ) * z := rfl
  have hvinv : (complexPolarChartUnit x : ℂ)⁻¹ = (t : ℂ) * z⁻¹ := by
    rw [hv, mul_inv, show (R : ℂ)⁻¹ = (t : ℂ) by simp [t]]
  apply Units.ext
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.swap, transvectionUnit,
    swap_matrix_two, transvection_matrix_two, chartTorus_matrix_two, complexDiskCompact_val]
  change _ = _ * _ * complexDiskMatrix (t • z)
  rw [complexDiskMatrix, ha, hvinv, hv]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, hconj, ← hx]
  simp only [Matrix.mul_fin_two, zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add]
  ext i j
  fin_cases i <;> fin_cases j
  · change 0 = -((t : ℂ) * z⁻¹) * ((ρ : ℂ) * (t : ℂ)) +
      (-((t : ℂ) * z⁻¹) * -((ρ : ℂ) * z)) * ((t : ℂ) * z⁻¹)
    field_simp [hz₀]
    ring
  · change 1 = -((t : ℂ) * z⁻¹) * -((t : ℂ) * z) +
      (-((t : ℂ) * z⁻¹) * -((ρ : ℂ) * z)) * ((ρ : ℂ) * (t : ℂ))
    rw [← ht₂]
    field_simp [hz₀]
  · change 1 = (R : ℂ) * z * ((t : ℂ) * z⁻¹)
    rw [← hRtC]
    field_simp [hz₀]
  · change (ρ : ℂ) * z = (R : ℂ) * z * ((ρ : ℂ) * (t : ℂ))
    rw [show (R : ℂ) * z * ((ρ : ℂ) * (t : ℂ)) =
      ((R : ℂ) * (t : ℂ)) * ((ρ : ℂ) * z) by ring, hRtC, one_mul]

/-- The rank-two simple-reflection cell has a unitary disk factor with the
diagonal from the complex chart and a single upper transvection. -/
def KPComplexRankOneIwasawaStatement : Prop :=
  ∀ x : ℂ,
    Matrix.GeneralLinearGroup.swap ℂ (0 : Fin 2) 1 *
      transvectionUnit (0 : Fin 2) 1 (by decide) x =
      Iwasawa.diagonalUnits (ComplexSwapJacquet.chartTorus (0 : Fin 2) 1 (complexPolarChartUnit x)) *
        transvectionUnit (0 : Fin 2) 1 (by decide) (-x) *
          complexDiskCompact (complexPolarRadius ‖x‖ • polarPhase 1 (Complex.arg x))

theorem kpComplexRankOneIwasawa : KPComplexRankOneIwasawaStatement :=
  complexPolarRankTwo

end Langlands.KazhdanPatterson
