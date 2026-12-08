import Langlands.Representation.Archimedean.ComplexUnitaryCompactChart
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRadialMellin
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneMoments
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Mellin transform of the angular average in the complex compact chart -/

open MeasureTheory Set
open scoped Real ENNReal

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne

open Langlands.Archimedean.ComplexUnitary (chartCompact chartCompact_val chartNormSq chartRadius
  swapRadial)
open Langlands.Archimedean.GLTwoModel (bottomMat nrm)
open Langlands.Archimedean.GLTwoKFinite (kU)

private def polarRow (p : ℝ × ℝ) : Fin 2 → ℂ :=
  ![(Real.sin (Real.arcsin p.1) : ℂ),
    (Real.cos (Real.arcsin p.1) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)]

private theorem nrm_polarRow (p : ℝ × ℝ) : nrm (polarRow p) = 1 := by
  change ‖(Real.sin (Real.arcsin p.1) : ℂ)‖ ^ 2 +
    ‖(Real.cos (Real.arcsin p.1) : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ ^ 2 = 1
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs,
    Real.sin_sq_add_cos_sq]

/-- The unitary matrix with bottom row `(sin (arcsin t), cos (arcsin t) exp(iθ))`. -/
def polarCompact (p : ℝ × ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  kU (polarRow p) (nrm_polarRow p)

theorem continuous_polarCompact : Continuous polarCompact := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [bottomMat, polarRow] <;> fun_prop

private theorem continuous_chartCompact : Continuous chartCompact := by
  apply continuous_induced_rng.2
  apply continuous_matrix
  intro i j
  have hr : Continuous chartRadius := by unfold chartRadius chartNormSq; fun_prop
  have hz (z : ℂ) : (chartRadius z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Langlands.Archimedean.ComplexUnitary.chartRadius_pos z).ne'
  fin_cases i <;> fin_cases j <;> simp [chartCompact_val]
  all_goals
    first
    | apply Continuous.div _ (Complex.continuous_ofReal.comp hr) hz
      fun_prop
    | exact (Complex.continuous_ofReal.comp hr).inv₀ hz

private theorem norm_polar {r θ : ℝ} (hr : 0 < r) :
    ‖Complex.polarCoord.symm (r, θ)‖ = r :=
  (Complex.norm_polarCoord_symm (r, θ)).trans (abs_of_pos hr)

theorem chartCompact_polar {r θ : ℝ} (hr : 0 < r) :
    chartCompact (Complex.polarCoord.symm (r, θ)) = polarCompact (radialParameter r, θ) := by
  have hrad : chartRadius (Complex.polarCoord.symm (r, θ)) = Real.sqrt (1 + r ^ 2) := by
    rw [chartRadius, chartNormSq, norm_polar hr]
  have hle : radialParameter r ≤ 1 := by
    apply inv_le_one_of_one_le₀
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (x := 1) (by linarith [sq_nonneg r])
  have hsin : Real.sin (Real.arcsin (radialParameter r)) = radialParameter r :=
    Real.sin_arcsin (by linarith [radialParameter_pos r]) hle
  have hcos : Real.cos (Real.arcsin (radialParameter r)) = r * radialParameter r := by
    have hs : (r * radialParameter r) ^ 2 = 1 - radialParameter r ^ 2 := by
      rw [mul_pow, radialParameter_sq]
      field_simp [show 1 + r ^ 2 ≠ 0 by positivity]
      ring
    rw [Real.cos_arcsin, ← hs, Real.sqrt_sq (mul_nonneg hr.le (radialParameter_pos r).le)]
  have hz : Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have ht : (radialParameter r : ℂ) = (Real.sqrt (1 + r ^ 2) : ℂ)⁻¹ :=
    Complex.ofReal_inv _
  apply Subtype.ext
  rw [chartCompact_val, hrad, hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarCompact, kU, bottomMat, polarRow, hsin, hcos, ht, div_eq_mul_inv, mul_comm,
      mul_left_comm, mul_assoc]

private theorem swapRadial_eq_cpow (u z : ℂ) :
    swapRadial u z = ((chartNormSq z : ℝ) : ℂ) ^ (-u - 1) := by
  have h : 0 < chartNormSq z := by unfold chartNormSq; positivity
  rw [swapRadial, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
    ← Complex.ofReal_log h.le, mul_comm]

private theorem continuous_swapRadial (u : ℂ) : Continuous (swapRadial u) := by
  have h : Continuous chartNormSq := by unfold chartNormSq; fun_prop
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (h.log (fun z => by unfold chartNormSq; positivity))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The unnormalized angular average at reciprocal row norm `t`. -/
def angularAverage (F : Matrix.unitaryGroup (Fin 2) ℂ → E) (t : ℝ) : E :=
  ∫ θ in Ioo (-π) π, F (polarCompact (t, θ))

private theorem integrable_chartKernel (F : Matrix.unitaryGroup (Fin 2) ℂ → E)
    (hF : Continuous F) {u : ℂ} (hu : 0 < u.re) :
    Integrable (fun z : ℂ => swapRadial u z • F (chartCompact z)) := by
  have hw : Integrable (swapRadial u) := by
    have he : swapRadial u = ComplexRankOneMoments.monomial 0 0 (-u - 1) := by
      funext z
      simp [swapRadial_eq_cpow, chartNormSq, ComplexRankOneMoments.monomial]
    rw [he]
    exact ComplexRankOneMoments.integrable_monomial 0 0 (d := -u - 1) (by simp; linarith)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine (hw.norm.mul_const B).mono'
    ((continuous_swapRadial u).smul (hF.comp continuous_chartCompact)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hB _ (mem_univ _)) (norm_nonneg _)

private theorem integrableOn_polarKernel {f : ℂ → E} (hf : Continuous f)
    (hi : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) Complex.polarCoord.target := by
  refine ⟨?_, ?_⟩
  · have hs : Continuous Complex.polarCoord.symm := by
      have he : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
        funext Complex.polarCoord_symm_apply
      rw [he]
      fun_prop
    exact (continuous_fst.smul (hf.comp hs)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_enorm]
    calc
      _ = ∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ := by
        apply setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet
        intro p hp
        have hr : 0 < p.1 := hp.1
        simp only [enorm_smul, ← ofReal_norm p.1, Real.norm_of_nonneg hr.le, smul_eq_mul]
      _ = ∫⁻ z : ℂ, ‖f z‖ₑ := Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)
      _ < ∞ := hi.hasFiniteIntegral

/-- On `Re(u) > 0`, the compact chart integral is the Mellin transform of the angular average. -/
theorem compactIntegral_eq_mellin (F : Matrix.unitaryGroup (Fin 2) ℂ → E)
    (hF : Continuous F) {u : ℂ} (hu : 0 < u.re) :
    (∫ z, swapRadial u z • F (chartCompact z)) =
      mellin ((Ioc 0 1).indicator (angularAverage F)) (2 * u) := by
  let f (z : ℂ) := swapRadial u z • F (chartCompact z)
  have hp := integrableOn_polarKernel (f := f)
    ((continuous_swapRadial u).smul (hF.comp continuous_chartCompact))
    (integrable_chartKernel F hF hu)
  change (∫ z, f z) = _
  rw [← Complex.integral_comp_polarCoord_symm f, polarCoord_target, Measure.volume_eq_prod]
  rw [setIntegral_prod _ (by simpa only [Complex.polarCoord_target, Measure.volume_eq_prod] using hp),
    ← radialIntegral_eq_mellin]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-π) π, r • f (Complex.polarCoord.symm (r, θ))) =
    r • (((1 + r ^ 2 : ℝ) : ℂ) ^ (-u - 1) • angularAverage F (radialParameter r))
  rw [angularAverage, ← integral_smul, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  dsimp only [f]
  rw [chartCompact_polar hr, swapRadial_eq_cpow, chartNormSq, norm_polar hr]

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOne
