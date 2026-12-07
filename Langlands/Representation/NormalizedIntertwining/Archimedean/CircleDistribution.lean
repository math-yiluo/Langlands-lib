import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotient
import Langlands.Representation.Archimedean.RealStandardModuleFourier
import Langlands.Representation.Archimedean.RealBlockFourierFinite
import Langlands.Representation.Archimedean.RealBlockRotation

/-!
# Distributions on the rotation group of `O(2)` from Fourier coefficients

Let `μ : ℤ → ℂ` grow at most polynomially. This module writes the functional
`φ ↦ (2π)⁻¹ ∑ₙ μₙ ∫₀^{2π} φ(r(θ)) e^{-inθ} dθ` on smooth functions as a finite sum of finite
measures on `O(2)`, supported on the rotations `r(θ)`, applied to even powers of the right
derivative along the rotation generator. Consequently `distributionTransform` with these data
sends a smooth function `f` on `GL_2(ℝ)` to `g ↦ (2π)⁻¹ ∑ₙ μₙ Φₙ(f)(g)`, where `Φₙ` is the
Library's `blockFourierCoefficient 2 0 n`. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator NNReal ENNReal
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.CircleDistribution

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.Archimedean.RealBlockFourierFinite

/-- The rotation `r(θ) = exp(θ W)` of `GL_2(ℝ)`. -/
abbrev rot (θ : ℝ) : Langlands.GeneralLinear 2 ℝ := blockRotation 2 0 θ

/-- The rotation generator `W = E₂₁ - E₁₂`. -/
abbrev rotGen : Matrix (Fin 2) (Fin 2) ℝ := rotationGenerator 2 0

theorem rot_add (θ φ : ℝ) : rot (θ + φ) = rot θ * rot φ := RealBlockRotation.blockRotation_add 2 0 θ φ

theorem rot_two_pi : rot (2 * Real.pi) = rot 0 := by
  show blockRotation 2 0 (2 * Real.pi) = blockRotation 2 0 0
  rw [RealBlockRotation.blockRotation_two_pi (by norm_num : 0 + 1 < 2),
    RealBlockRotation.blockRotation_zero]

theorem rotGen_conjTranspose : rotGen.conjTranspose = -rotGen :=
  skewAdjoint.mem_iff.mp (rotationGenerator_mem_skewAdjoint 2 0)

/-- Iterated right derivatives of smooth functions are smooth. -/
theorem contMDiff_iteratedRightDerivative {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (D : List (Matrix (Fin 2) (Fin 2) ℝ)) :
    ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ (iteratedRightDerivative ℝ D h) := by
  induction D with
  | nil => simpa [iteratedRightDerivative] using hh
  | cons X D ih =>
    simpa [iteratedRightDerivative] using contMDiff_rightDerivative ih X

/-- The right derivative along `W` at `r(θ)` is the derivative of `t ↦ h(r(t))` at `θ`. -/
theorem hasDerivAt_rot_comp {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (θ : ℝ) :
    HasDerivAt (fun t => h (rot t)) (rightDerivative (matrixModel ℝ 2) rotGen h (rot θ)) θ := by
  have h0 := hasDerivAt_mul_matrixExpUnit_smul (hh.of_le (by simp)) (rot θ) rotGen
  have e : (fun s : ℝ => h (rot θ * matrixExpUnit 2 (s • rotGen))) =
      fun s => h (rot (θ + s)) := by
    funext s
    rw [rot_add]
    rfl
  rw [e] at h0
  have h1 : HasDerivAt (fun s : ℝ => h (rot (θ + s)))
      (rightDerivative (matrixModel ℝ 2) rotGen h (rot θ)) (θ - θ) := by
    simpa using h0
  have h2 := h1.comp_sub_const θ θ
  simpa only [add_sub_cancel] using h2

theorem iteratedRightDerivative_replicate_rot {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (q : ℕ) (θ : ℝ) :
    iteratedRightDerivative ℝ (List.replicate q rotGen) h (rot θ) =
      iteratedDeriv q (fun t => h (rot t)) θ := by
  induction q generalizing θ with
  | zero => simp [iteratedRightDerivative]
  | succ q ih =>
    have hs := contMDiff_iteratedRightDerivative hh (List.replicate q rotGen)
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv q (fun t => h (rot t)) =
        fun t => iteratedRightDerivative ℝ (List.replicate q rotGen) h (rot t) :=
      funext fun t => (ih t).symm
    rw [hfun, (hasDerivAt_rot_comp hs θ).deriv]
    simp [iteratedRightDerivative, List.replicate_succ]

theorem hasDerivAt_iteratedDeriv_rot {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (q : ℕ) (θ : ℝ) :
    HasDerivAt (iteratedDeriv q fun t => h (rot t))
      (iteratedDeriv (q + 1) (fun t => h (rot t)) θ) θ := by
  have hs := contMDiff_iteratedRightDerivative hh (List.replicate q rotGen)
  have hfun : iteratedDeriv q (fun t => h (rot t)) =
      fun t => iteratedRightDerivative ℝ (List.replicate q rotGen) h (rot t) :=
    funext fun t => (iteratedRightDerivative_replicate_rot hh q t).symm
  rw [hfun, ← iteratedRightDerivative_replicate_rot hh (q + 1) θ]
  simpa [iteratedRightDerivative, List.replicate_succ] using hasDerivAt_rot_comp hs θ

theorem continuous_iteratedDeriv_rot {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (q : ℕ) :
    Continuous (iteratedDeriv q fun t => h (rot t)) := by
  have hfun : iteratedDeriv q (fun t => h (rot t)) =
      fun t => iteratedRightDerivative ℝ (List.replicate q rotGen) h (rot t) :=
    funext fun t => (iteratedRightDerivative_replicate_rot hh q t).symm
  rw [hfun]
  exact (contMDiff_iteratedRightDerivative hh _).continuous.comp (continuous_blockRotation 2 0)

theorem iteratedDeriv_rot_periodic {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (q : ℕ) :
    iteratedDeriv q (fun t => h (rot t)) (2 * Real.pi) =
      iteratedDeriv q (fun t => h (rot t)) 0 := by
  rw [← iteratedRightDerivative_replicate_rot hh, ← iteratedRightDerivative_replicate_rot hh,
    rot_two_pi]

/-! ## Fourier coefficients of derivatives -/

theorem hasDerivAt_expNeg (k : ℤ) (t : ℝ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)))
      (-((k : ℂ) * Complex.I) * Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))) t := by
  have h1 : HasDerivAt (fun θ : ℝ => -((k : ℂ) * (θ : ℂ) * Complex.I))
      (-((k : ℂ) * 1 * Complex.I)) t :=
    (((hasDerivAt_id t).ofReal_comp).const_mul (k : ℂ)).mul_const Complex.I |>.neg
  have := h1.cexp
  convert this using 1
  ring

theorem expNeg_two_pi (k : ℤ) :
    Complex.exp (-((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
  rw [show -((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-k)

/-- The Fourier coefficient of a derivative: `coeff k v' = i k · coeff k v` for a periodic
`C¹` function `v`. -/
theorem coeff_deriv {v v' : ℝ → ℂ} (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v')
    (hper : v (2 * Real.pi) = v 0) (k : ℤ) :
    coeff k v' = ((k : ℂ) * Complex.I) * coeff k v := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
    (u := fun θ : ℝ => Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)))
    (u' := fun θ : ℝ => -((k : ℂ) * Complex.I) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)))
    (v := v) (v' := v') (fun t _ => hasDerivAt_expNeg k t) (fun t _ => hv t)
    ((by fun_prop : Continuous fun θ : ℝ =>
      -((k : ℂ) * Complex.I) * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))).intervalIntegrable
        _ _)
    (hv'.intervalIntegrable _ _)
  unfold coeff
  have e1 : (∫ θ in (0 : ℝ)..2 * Real.pi,
      v' θ * Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))) =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) * v' θ :=
    intervalIntegral.integral_congr fun θ _ => mul_comm _ _
  rw [e1, hibp, expNeg_two_pi, hper]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, sub_self,
    zero_sub]
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  ring

theorem coeff_iteratedDeriv_rot {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) (q : ℕ) (k : ℤ) :
    coeff k (iteratedDeriv q fun t => h (rot t)) =
      ((k : ℂ) * Complex.I) ^ q * coeff k (fun t => h (rot t)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [coeff_deriv (v := iteratedDeriv q fun t => h (rot t))
      (fun t => hasDerivAt_iteratedDeriv_rot hh q t) (continuous_iteratedDeriv_rot hh (q + 1))
      (iteratedDeriv_rot_periodic hh q) k, ih, pow_succ]
    ring

/-! ## Pairing with an absolutely convergent Fourier series -/

/-- The continuous function `K(θ) = ∑ₙ κₙ e^{inθ}`. -/
def density (κ : ℤ → ℂ) (θ : ℝ) : ℂ := ∑' n, κ n * expMode n θ

theorem norm_expMode (n : ℤ) (θ : ℝ) : ‖expMode n θ‖ = 1 := by
  unfold expMode
  rw [Complex.norm_exp]
  simp

theorem continuous_density {κ : ℤ → ℂ} (hκ : Summable fun n => ‖κ n‖) :
    Continuous (density κ) := by
  refine continuous_tsum (fun n => continuous_const.mul (continuous_expMode n)) hκ
    fun n θ => ?_
  rw [norm_mul, norm_expMode, mul_one]

/-- `∫₀^{2π} v(θ) K(θ) dθ = ∑ₙ κₙ coeff_{-n}(v)` for continuous `v`. -/
theorem hasSum_integral_mul_density {κ : ℤ → ℂ} (hκ : Summable fun n => ‖κ n‖) {v : ℝ → ℂ}
    (hv : Continuous v) :
    HasSum (fun n => κ n * coeff (-n) v)
      (∫ θ in (0 : ℝ)..2 * Real.pi, v θ * density κ θ) := by
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hv.continuousOn
  let f : ℤ → C(ℝ, ℂ) := fun n =>
    ⟨fun θ => v θ * (κ n * expMode n θ), hv.mul (continuous_const.mul (continuous_expMode n))⟩
  have hsum : Summable fun n : ℤ =>
      ‖(f n).restrict (⟨Set.uIcc 0 (2 * Real.pi), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hκ.mul_left (max B 0))
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f, norm_mul, norm_expMode,
      mul_one]
    exact mul_le_mul_of_nonneg_right ((hB x x.2).trans (le_max_left _ _)) (norm_nonneg _)
  have h := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  have e1 : ∀ n, (∫ x in (0 : ℝ)..2 * Real.pi, f n x) = κ n * coeff (-n) v := by
    intro n
    simp only [f, ContinuousMap.coe_mk, coeff]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [expMode]
    push_cast
    ring_nf
  have e2 : (∫ x in (0 : ℝ)..2 * Real.pi, ∑' n, f n x) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, v θ * density κ θ := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [f, ContinuousMap.coe_mk, density]
    rw [tsum_mul_left]
  simpa only [e1, e2] using h


/-- Even right derivatives along `W` paired with `K = ∑ κₙ e^{inθ}` and combined binomially
give `∑ₙ κₙ (1 + n²)^M coeff_{-n}(h ∘ r)`. -/
theorem hasSum_pairing {h : Langlands.GeneralLinear 2 ℝ → ℂ}
    (hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h) {κ : ℤ → ℂ} (hκ : Summable fun n => ‖κ n‖)
    (M : ℕ) :
    HasSum (fun n => κ n * (1 + (n : ℂ) ^ 2) ^ M * coeff (-n) (fun t => h (rot t)))
      (∑ j ∈ Finset.range (M + 1), (M.choose j : ℂ) * (-1) ^ j *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          iteratedRightDerivative ℝ (List.replicate (2 * j) rotGen) h (rot θ) * density κ θ) := by
  have hj : ∀ j ∈ Finset.range (M + 1), HasSum
      (fun n => (M.choose j : ℂ) * (-1) ^ j *
        (κ n * coeff (-n) (iteratedDeriv (2 * j) fun t => h (rot t))))
      ((M.choose j : ℂ) * (-1) ^ j *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          iteratedRightDerivative ℝ (List.replicate (2 * j) rotGen) h (rot θ) * density κ θ) := by
    intro j _
    have e : (fun θ => iteratedRightDerivative ℝ (List.replicate (2 * j) rotGen) h (rot θ) *
        density κ θ) = fun θ => iteratedDeriv (2 * j) (fun t => h (rot t)) θ * density κ θ :=
      funext fun θ => by rw [iteratedRightDerivative_replicate_rot hh]
    rw [e]
    exact (hasSum_integral_mul_density hκ (continuous_iteratedDeriv_rot hh (2 * j))).mul_left _
  have hs := hasSum_sum hj
  convert hs using 1
  funext n
  simp only [coeff_iteratedDeriv_rot hh]
  rw [add_comm (1 : ℂ), add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsq : (((-n : ℤ) : ℂ) * Complex.I) ^ 2 = -((n : ℂ) ^ 2) := by
    push_cast
    linear_combination (n : ℂ) ^ 2 * Complex.I_sq
  have h1 : ((-1 : ℂ)) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  rw [pow_mul, hsq, neg_pow ((n : ℂ) ^ 2)]
  linear_combination (-((M.choose j : ℂ) * κ n * coeff (-n) (fun t => h (rot t)) *
    ((n : ℂ) ^ 2) ^ j)) * h1

/-! ## Measures on the rotations of `O(2)` -/

/-- The rotation `r(θ)` as an element of `O(2)`. -/
def rotK (θ : ℝ) : unitaryCompact ℝ 2 := ⟨rot θ, blockRotation_mem_unitaryCompact 2 0 θ⟩

theorem continuous_rotK : Continuous rotK :=
  (continuous_blockRotation 2 0).subtype_mk _

section Measures

variable [MeasurableSpace (unitaryCompact ℝ 2)] [BorelSpace (unitaryCompact ℝ 2)]

/-- The image in `O(2)` of the measure `max(w(θ), 0) dθ` on `(0, 2π]`. -/
def rotMeasure (w : ℝ → ℝ) : Measure (unitaryCompact ℝ 2) :=
  Measure.map rotK ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
    fun θ => ENNReal.ofReal (w θ))

omit [BorelSpace (unitaryCompact ℝ 2)] in
theorem isFiniteMeasure_rotMeasure {w : ℝ → ℝ} (hw : Continuous w) :
    IsFiniteMeasure (rotMeasure w) := by
  have : IsFiniteMeasure ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
      fun θ => ENNReal.ofReal (w θ)) :=
    isFiniteMeasure_withDensity_ofReal
      ((hw.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).hasFiniteIntegral)
  unfold rotMeasure
  infer_instance

theorem integral_rotMeasure {w : ℝ → ℝ} (hw : Continuous w) {Φ : unitaryCompact ℝ 2 → ℂ}
    (hΦ : Continuous Φ) :
    ∫ k, Φ k ∂rotMeasure w =
      ∫ θ in (0 : ℝ)..2 * Real.pi, Φ (rotK θ) * ((max (w θ) 0 : ℝ) : ℂ) := by
  unfold rotMeasure
  rw [integral_map continuous_rotK.aemeasurable hΦ.aestronglyMeasurable]
  have hm : Measurable fun θ => (w θ).toNNReal := hw.measurable.real_toNNReal
  rw [show (fun θ => ENNReal.ofReal (w θ)) = fun θ => (((w θ).toNNReal : ℝ≥0) : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul hm,
    intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp only [NNReal.smul_def, Real.coe_toNNReal', Complex.real_smul]
  ring

end Measures

/-! ## The distribution attached to polynomially bounded coefficients -/

/-- The four real parts `(Re K)⁺, (Re K)⁻, (Im K)⁺, (Im K)⁻` of `K`, as weights. -/
def partWeight (K : ℝ → ℂ) : Fin 4 → ℝ → ℝ :=
  ![fun θ => (K θ).re, fun θ => -(K θ).re, fun θ => (K θ).im, fun θ => -(K θ).im]

/-- The signs `1, -1, i, -i` recombining the weights `partWeight K` into `K`. -/
def partSign : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

theorem continuous_partWeight {K : ℝ → ℂ} (hK : Continuous K) (i : Fin 4) :
    Continuous (partWeight K i) := by
  fin_cases i
  · exact Complex.continuous_re.comp hK
  · exact (Complex.continuous_re.comp hK).neg
  · exact Complex.continuous_im.comp hK
  · exact (Complex.continuous_im.comp hK).neg

theorem sum_partSign_mul (K : ℝ → ℂ) (θ : ℝ) :
    ∑ i, partSign i * ((max (partWeight K i θ) 0 : ℝ) : ℂ) = K θ := by
  simp only [Fin.sum_univ_four, partSign, partWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hre := max_zero_sub_eq_self (K θ).re
  have him := max_zero_sub_eq_self (K θ).im
  calc _ = (((max (K θ).re 0 - max (-(K θ).re) 0 : ℝ)) : ℂ) +
        ((max (K θ).im 0 - max (-(K θ).im) 0 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
    _ = K θ := by rw [hre, him, Complex.re_add_im]


theorem summable_norm_coefficientDensity {μ : ℤ → ℂ} {C : ℝ} {p : ℕ}
    (hμ : ∀ n : ℤ, ‖μ n‖ ≤ C * (1 + |(n : ℝ)|) ^ p) :
    Summable fun n : ℤ => ‖μ (-n) / ((1 + (n : ℂ) ^ 2) ^ (p + 1) * (2 * Real.pi))‖ := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hμ 0)
    simpa using this
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left (C / (2 * Real.pi))) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  have hsq : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := lt_of_lt_of_le one_pos (hn1.trans hsq)
  have hnorm : ‖(1 + (n : ℂ) ^ 2)‖ = 1 + (n : ℝ) ^ 2 := by
    rw [show (1 + (n : ℂ) ^ 2) = ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2pi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_norm, norm_div, norm_mul, norm_pow, hnorm, h2pi]
  have hμn : ‖μ (-n)‖ ≤ C * (1 + (n : ℝ) ^ 2) ^ p := by
    refine (hμ (-n)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ p) hC)
    push_cast
    rw [abs_neg]
    linarith
  rw [div_le_iff₀ (by positivity)]
  have e : C * (1 + (n : ℝ) ^ 2) ^ p * ((1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 2) =
      C / (2 * Real.pi) * (1 / (n : ℝ) ^ 2) *
        ((1 + (n : ℝ) ^ 2) ^ (p + 1) * (2 * Real.pi)) := by
    field_simp
    ring
  rw [← e]
  refine hμn.trans (le_mul_of_one_le_right (by positivity) ?_)
  rw [le_div_iff₀ hpos]
  linarith

/-- **Distributions on `O(2)` from Fourier coefficients.** If `‖μₙ‖ ≤ C (1 + |n|)^p`, then
there are words `D_j` in the rotation generator, coefficients `c_j` and finite Borel measures
`ν_j` on `O(2)` such that for every smooth `f` on `GL_2(ℝ)` and every `g`,
`distributionTransform ℝ D c ν f g = ∑ₙ μₙ Φₙ(f)(g) / (2π)`, the series converging, where
`Φₙ = blockFourierCoefficient 2 0 n`. -/
theorem exists_circleDistribution {μ : ℤ → ℂ} {C : ℝ} {p : ℕ}
    (hμ : ∀ n : ℤ, ‖μ n‖ ≤ C * (1 + |(n : ℝ)|) ^ p) :
    letI : MeasurableSpace (unitaryCompact ℝ 2) := borel _
    ∃ (r : ℕ) (D : Fin r → List (Matrix (Fin 2) (Fin 2) ℝ)) (c : Fin r → ℂ)
      (ν : Fin r → Measure (unitaryCompact ℝ 2)),
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
      ∀ f : Langlands.GeneralLinear 2 ℝ → ℂ, ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f →
        ∀ g : Langlands.GeneralLinear 2 ℝ,
          HasSum (fun n => μ n * blockFourierCoefficient 2 0 n f g / (2 * Real.pi))
            (distributionTransform ℝ D c ν f g) := by
  let _ : MeasurableSpace (unitaryCompact ℝ 2) := borel _
  have _ : BorelSpace (unitaryCompact ℝ 2) := ⟨rfl⟩
  let M := p + 1
  let κ : ℤ → ℂ := fun n => μ (-n) / ((1 + (n : ℂ) ^ 2) ^ M * (2 * Real.pi))
  have hκ : Summable fun n => ‖κ n‖ := summable_norm_coefficientDensity hμ
  let K := density κ
  have hK : Continuous K := continuous_density hκ
  let e : Fin 4 × Fin (M + 1) ≃ Fin (4 * (M + 1)) := finProdFinEquiv
  let D : Fin (4 * (M + 1)) → List (Matrix (Fin 2) (Fin 2) ℝ) := fun k =>
    List.replicate (2 * ((e.symm k).2 : ℕ)) rotGen
  let c : Fin (4 * (M + 1)) → ℂ := fun k =>
    partSign (e.symm k).1 * (M.choose (e.symm k).2 : ℂ) * (-1) ^ ((e.symm k).2 : ℕ)
  let ν : Fin (4 * (M + 1)) → Measure (unitaryCompact ℝ 2) := fun k =>
    rotMeasure (partWeight K (e.symm k).1)
  refine ⟨4 * (M + 1), D, c, ν, fun k => isFiniteMeasure_rotMeasure (continuous_partWeight hK _),
    fun k X hX => ?_, fun f hf g => ?_⟩
  · rw [List.eq_of_mem_replicate hX]
    exact rotGen_conjTranspose
  let h : Langlands.GeneralLinear 2 ℝ → ℂ :=
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear 2 ℝ) g f
  have hh : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ h := hf.comp contMDiff_mul_right
  let R : ℕ → ℝ → ℂ := fun j θ =>
    iteratedRightDerivative ℝ (List.replicate (2 * j) rotGen) h (rot θ)
  have hR : ∀ j, Continuous (R j) := fun j =>
    (contMDiff_iteratedRightDerivative hh _).continuous.comp (continuous_blockRotation 2 0)
  have hj : ∀ j : ℕ, ∑ i, partSign i * (M.choose j : ℂ) * (-1) ^ j *
      (∫ θ in (0 : ℝ)..2 * Real.pi, R j θ * ((max (partWeight K i θ) 0 : ℝ) : ℂ)) =
      (M.choose j : ℂ) * (-1) ^ j * ∫ θ in (0 : ℝ)..2 * Real.pi, R j θ * K θ := by
    intro j
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin 4)), IntervalIntegrable
        (fun θ => partSign i * (R j θ * ((max (partWeight K i θ) 0 : ℝ) : ℂ))) volume 0
          (2 * Real.pi) := fun i _ =>
      (continuous_const.mul ((hR j).mul (Complex.continuous_ofReal.comp
        ((continuous_partWeight hK i).max continuous_const)))).intervalIntegrable _ _
    calc _ = (M.choose j : ℂ) * (-1) ^ j * ∑ i, ∫ θ in (0 : ℝ)..2 * Real.pi,
          partSign i * (R j θ * ((max (partWeight K i θ) 0 : ℝ) : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [intervalIntegral.integral_const_mul]
          ring
      _ = _ := by
          rw [← intervalIntegral.integral_finsetSum hint]
          congr 1
          refine intervalIntegral.integral_congr fun θ _ => ?_
          rw [← sum_partSign_mul K θ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hΦ : ∀ q, Continuous fun x : unitaryCompact ℝ 2 =>
      iteratedRightDerivative ℝ (List.replicate q rotGen) h (x : Langlands.GeneralLinear 2 ℝ) :=
    fun q => (contMDiff_iteratedRightDerivative hh _).continuous.comp continuous_subtype_val
  have hval : distributionTransform ℝ D c ν f g =
      ∑ j ∈ Finset.range (M + 1), (M.choose j : ℂ) * (-1) ^ j *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          iteratedRightDerivative ℝ (List.replicate (2 * j) rotGen) h (rot θ) * density κ θ := by
    calc distributionTransform ℝ D c ν f g
        = ∑ ij : Fin 4 × Fin (M + 1), partSign ij.1 * (M.choose ij.2 : ℂ) * (-1) ^ (ij.2 : ℕ) *
            ∫ x, iteratedRightDerivative ℝ (List.replicate (2 * (ij.2 : ℕ)) rotGen) h
              (x : Langlands.GeneralLinear 2 ℝ) ∂rotMeasure (partWeight K ij.1) :=
          Fintype.sum_equiv e.symm _ _ fun k => rfl
      _ = ∑ j : Fin (M + 1), ∑ i : Fin 4, partSign i * (M.choose j : ℂ) * (-1) ^ (j : ℕ) *
            ∫ x, iteratedRightDerivative ℝ (List.replicate (2 * (j : ℕ)) rotGen) h
              (x : Langlands.GeneralLinear 2 ℝ) ∂rotMeasure (partWeight K i) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = ∑ j : Fin (M + 1), (M.choose (j : ℕ) : ℂ) * (-1) ^ (j : ℕ) *
            ∫ θ in (0 : ℝ)..2 * Real.pi, R j θ * K θ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hj j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_rotMeasure (continuous_partWeight hK i) (hΦ _)]
          rfl
      _ = _ := Fin.sum_univ_eq_sum_range (fun j => (M.choose j : ℂ) * (-1) ^ j *
            ∫ θ in (0 : ℝ)..2 * Real.pi, R j θ * K θ) (M + 1)
  have hp := hasSum_pairing hh hκ M
  rw [← hval] at hp
  have hfun : ∀ n : ℤ, κ n * (1 + (n : ℂ) ^ 2) ^ M * coeff (-n) (fun t => h (rot t)) =
      μ (-n) * blockFourierCoefficient 2 0 (-n) f g / (2 * Real.pi) := by
    intro n
    rw [blockFourierCoefficient_eq_coeff]
    have hne : (1 + (n : ℂ) ^ 2) ^ M ≠ 0 := by
      refine pow_ne_zero _ ?_
      rw [show (1 + (n : ℂ) ^ 2) = ((1 + (n : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    change μ (-n) / ((1 + (n : ℂ) ^ 2) ^ M * (2 * Real.pi)) * (1 + (n : ℂ) ^ 2) ^ M *
      coeff (-n) (fun θ => f (blockRotation 2 0 θ * g)) = _
    field_simp
  simp only [hfun] at hp
  exact (Equiv.neg ℤ).hasSum_iff.mp hp

end Langlands.NormalizedIntertwining.Archimedean.CircleDistribution
