import Batteries.Tactic.OpenPrivate
import Langlands.LocalFactor.Archimedean.ComplexTateProof
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A regularized Fourier transform of a homogeneous kernel on `ℂ`

See the Markdown page of this module.
-/

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped SchwartzMap Topology ENNReal ContDiff

open private zeta_fourier_mul_Gammaℂ shift from Langlands.LocalFactor.Archimedean.ComplexTateProof

namespace Langlands.KazhdanPatterson.ComplexRegularizedTate

open Langlands.LocalFactor.ComplexTate (measure direction integrand zeta traceChar fourier
  tate_identity gaussSchwartz gaussSchwartz_apply gaussian integral_exp_mul_gaussian
  zeta_gaussian zeta_const_mul integrable_integrand measurable_integrand)

local instance : Measure.IsAddHaarMeasure measure :=
  Measure.IsAddHaarMeasure.smul volume (by simp) (by simp)

/-! ## The kernel and its derivative -/

/-- The homogeneous kernel `v ↦ (v/|v|)^d |v|^(2σ-2)` on `ℂ`, with value `0` at `0`. -/
def kernel (d : ℤ) (σ : ℂ) (v : ℂ) : ℂ :=
  if v = 0 then 0 else direction v ^ d * (‖v‖ : ℂ) ^ (2 * σ - 2)

/-- The derivative of `kernel d σ` in the real direction `1`. -/
def kernelDeriv (d : ℤ) (σ : ℂ) (v : ℂ) : ℂ :=
  kernel d σ v * ((d : ℂ) / v + (2 * σ - 2 - d) * (v.re : ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ))

theorem integrand_eq (f : ℂ → ℂ) (d : ℤ) (σ v : ℂ) :
    integrand f d σ v = f v * kernel d σ v := by
  unfold integrand kernel
  split_ifs <;> ring

theorem kernel_zero (d : ℤ) (σ : ℂ) : kernel d σ 0 = 0 := by
  simp [kernel]

theorem norm_kernel {v : ℂ} (hv : v ≠ 0) (d : ℤ) (σ : ℂ) :
    ‖kernel d σ v‖ = ‖v‖ ^ (2 * σ.re - 2) := by
  have h := Langlands.LocalFactor.ComplexTate.norm_integrand hv (fun _ => (1 : ℂ)) d σ
  rw [integrand_eq, one_mul] at h
  simpa using h

private theorem ofReal_cpow_two_mul' {r : ℝ} (hr : 0 < r) (t : ℂ) :
    ((r : ℝ) : ℂ) ^ (2 * t) = ((r ^ 2 : ℝ) : ℂ) ^ t := by
  have h1 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr 2).ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
    ← Complex.ofReal_log hr.le, ← Complex.ofReal_log (pow_pos hr 2).le, Real.log_pow]
  push_cast
  ring_nf

/-- Away from `0` the kernel is `v^d (|v|²)^(σ - 1 - d/2)`. -/
theorem kernel_eq_of_ne {v : ℂ} (hv : v ≠ 0) (d : ℤ) (σ : ℂ) :
    kernel d σ v = v ^ d * ((‖v‖ ^ 2 : ℝ) : ℂ) ^ (σ - 1 - (d : ℂ) / 2) := by
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  have hn' : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsplit : ((‖v‖ : ℝ) : ℂ) ^ ((2 * σ - 2) - (d : ℂ)) =
      ((‖v‖ : ℝ) : ℂ) ^ (2 * σ - 2) / ((‖v‖ : ℝ) : ℂ) ^ d := by
    rw [Complex.cpow_sub _ _ hn', Complex.cpow_intCast]
  simp only [kernel, hv, ↓reduceIte]
  rw [direction, div_zpow, ← ofReal_cpow_two_mul' hn,
    show 2 * (σ - 1 - (d : ℂ) / 2) = (2 * σ - 2) - (d : ℂ) by ring, hsplit]
  have hz : ((‖v‖ : ℝ) : ℂ) ^ d ≠ 0 := zpow_ne_zero _ hn'
  field_simp

/-- The kernel is differentiable in the real direction `1` away from `0`. -/
theorem hasDerivAt_kernel {v : ℂ} (hv : v ≠ 0) (d : ℤ) (σ : ℂ) :
    HasDerivAt (fun t : ℝ => kernel d σ (v + (t : ℂ))) (kernelDeriv d σ v) 0 := by
  set c : ℂ := σ - 1 - (d : ℂ) / 2 with hc
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  -- the affine path
  have hpath : HasDerivAt (fun t : ℝ => v + (t : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add v
  -- the zpow factor
  have hv0 : v + ((0 : ℝ) : ℂ) ≠ 0 := by simpa using hv
  have h1 : HasDerivAt (fun t : ℝ => (v + (t : ℂ)) ^ d)
      ((d : ℂ) * (v + ((0 : ℝ) : ℂ)) ^ (d - 1) * 1) 0 :=
    HasDerivAt.comp (h := fun t : ℝ => v + (t : ℂ)) (0 : ℝ)
      (hasDerivAt_zpow d (v + ((0 : ℝ) : ℂ)) (Or.inl hv0)) hpath
  -- the norm-square factor
  have hsq : HasDerivAt (fun t : ℝ => ‖v + (t : ℂ)‖ ^ 2) (2 * v.re) 0 := by
    have hpath' : HasDerivAt (fun t : ℝ => v + (t : ℂ)) (1 : ℂ) 0 := hpath
    have := hpath'.norm_sq
    simpa [Complex.inner, mul_comm] using this
  have hslit : (((‖v + ((0 : ℝ) : ℂ)‖ ^ 2 : ℝ)) : ℂ) ∈ slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (pow_pos (norm_pos_iff.mpr hv0) 2)
  have h2 : HasDerivAt (fun t : ℝ => ((‖v + (t : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ c)
      (c * (((‖v + ((0 : ℝ) : ℂ)‖ ^ 2 : ℝ)) : ℂ) ^ (c - 1) * ((2 * v.re : ℝ) : ℂ)) 0 :=
    HasDerivAt.comp (h := fun t : ℝ => ((‖v + (t : ℂ)‖ ^ 2 : ℝ) : ℂ)) (0 : ℝ)
      (Complex.hasStrictDerivAt_cpow_const (c := c) hslit).hasDerivAt hsq.ofReal_comp
  have hprod := h1.mul h2
  -- identify the function near `0`
  have hev : (fun t : ℝ => kernel d σ (v + (t : ℂ))) =ᶠ[𝓝 0]
      fun t : ℝ => (v + (t : ℂ)) ^ d * ((‖v + (t : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ c := by
    have hcont : Continuous fun t : ℝ => v + (t : ℂ) := by fun_prop
    have hne : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), v + (t : ℂ) ≠ 0 :=
      ContinuousAt.eventually_ne (g := fun t : ℝ => v + (t : ℂ)) hcont.continuousAt hv0
    filter_upwards [hne] with t ht
    exact kernel_eq_of_ne ht d σ
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  -- identify the derivative
  have hN : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hn 2).ne'
  rw [kernelDeriv, kernel_eq_of_ne hv]
  simp only [add_zero, Complex.ofReal_zero]
  set N : ℂ := ((‖v‖ ^ 2 : ℝ) : ℂ) with hNdef
  have hNc : N ^ (c - 1) = N ^ c * N⁻¹ := by
    rw [Complex.cpow_sub _ _ hN, Complex.cpow_one, div_eq_mul_inv]
  rw [hNc, zpow_sub₀ hv, zpow_one]
  have h2c : 2 * c = 2 * σ - 2 - d := by rw [hc]; ring
  have hcexp : c = (2 * σ - 2 - d) / 2 := by rw [← h2c]; ring
  rw [hcexp]
  push_cast
  field_simp

/-- The derivative of the kernel is bounded by `(|d| + |2σ - 2 - d|) |v|^(2 Re σ - 3)`. -/
theorem norm_kernelDeriv_le {v : ℂ} (hv : v ≠ 0) (d : ℤ) (σ : ℂ) :
    ‖kernelDeriv d σ v‖ ≤ (‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖v‖ ^ (2 * σ.re - 3) := by
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.mpr hv
  rw [kernelDeriv, norm_mul, norm_kernel hv]
  have hfac : ‖(d : ℂ) / v + (2 * σ - 2 - d) * (v.re : ℂ) / ((‖v‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖v‖⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add (by rw [norm_div, div_eq_mul_inv]) ?_
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_le_iff₀ (by positivity), pow_two, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    exact Complex.abs_re_le_norm v
  calc ‖v‖ ^ (2 * σ.re - 2) * ‖(d : ℂ) / v + (2 * σ - 2 - d) * (v.re : ℂ) /
        ((‖v‖ ^ 2 : ℝ) : ℂ)‖
      ≤ ‖v‖ ^ (2 * σ.re - 2) * ((‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖v‖⁻¹) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖) * ‖v‖ ^ (2 * σ.re - 3) := by
        rw [show 2 * σ.re - 3 = (2 * σ.re - 2) + (-1) by ring,
          Real.rpow_add hn, Real.rpow_neg_one]
        ring

theorem measurable_kernel (d : ℤ) (σ : ℂ) : Measurable (kernel d σ) := by
  have h : kernel d σ = integrand (fun _ => (1 : ℂ)) d σ := by
    funext v; rw [integrand_eq, one_mul]
  rw [h]
  exact measurable_integrand measurable_const d σ

theorem measurable_kernelDeriv (d : ℤ) (σ : ℂ) : Measurable (kernelDeriv d σ) := by
  unfold kernelDeriv
  have := measurable_kernel d σ
  fun_prop

/-! ## The character and the Fourier transform -/

theorem norm_traceChar (z : ℂ) : ‖traceChar z‖ = 1 := by
  rw [traceChar, show 4 * (Real.pi : ℂ) * I * (z.re : ℂ) =
    ((4 * Real.pi * z.re : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_traceChar : Continuous traceChar := by
  unfold traceChar
  fun_prop

/-- The derivative of `t ↦ traceChar (x (v + t))` along the real line. -/
theorem hasDerivAt_traceChar_line (x v : ℂ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => traceChar (x * (v + (t : ℂ))))
      (4 * (Real.pi : ℂ) * I * (x.re : ℂ) * traceChar (x * (v + (t₀ : ℂ)))) t₀ := by
  set a : ℂ := 4 * (Real.pi : ℂ) * I * ((x * v).re : ℂ)
  set b : ℂ := 4 * (Real.pi : ℂ) * I * (x.re : ℂ)
  have hfun : (fun t : ℝ => traceChar (x * (v + (t : ℂ)))) =
      fun t : ℝ => Complex.exp (a + b * (t : ℂ)) := by
    funext t
    simp only [traceChar, a, b, mul_add, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    push_cast
    ring_nf
  have h : HasDerivAt (fun t : ℝ => a + b * (t : ℂ)) b t₀ := by
    simpa using ((hasDerivAt_id t₀).ofReal_comp.const_mul b).const_add a
  have hval : traceChar (x * (v + (t₀ : ℂ))) = Complex.exp (a + b * (t₀ : ℂ)) :=
    congrFun hfun t₀
  rw [hfun, hval, mul_comm]
  exact h.cexp

theorem integrable_schwartz (f : 𝓢(ℂ, ℂ)) : Integrable (fun x => f x) measure :=
  f.integrable.smul_measure (by simp)

/-- The Fourier transform, with respect to `traceChar`, of an integrable function. -/
def transform (φ : ℂ → ℂ) (z : ℂ) : ℂ := ∫ v, traceChar (z * v) * φ v ∂measure

theorem norm_transform_le {φ : ℂ → ℂ} (z : ℂ) :
    ‖transform φ z‖ ≤ ∫ v, ‖φ v‖ ∂measure := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext v
  rw [norm_mul, norm_traceChar, one_mul]

theorem continuous_transform {φ : ℂ → ℂ} (hφ : Integrable φ measure) :
    Continuous (transform φ) := by
  refine continuous_of_dominated (bound := fun v => ‖φ v‖) (fun z => ?_) (fun z => ?_)
    hφ.norm (Eventually.of_forall fun v => ?_)
  · exact ((continuous_traceChar.comp (by fun_prop)).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable
  · exact Eventually.of_forall fun v => by rw [norm_mul, norm_traceChar, one_mul]
  · exact (continuous_traceChar.comp (by fun_prop)).mul continuous_const

/-- The Fourier transform of a Schwartz function differentiates in the real direction to the
Fourier transform of its product with `4πi Re x`. -/
theorem hasLineDerivAt_fourier (g f : 𝓢(ℂ, ℂ))
    (hfg : ∀ x, f x = 4 * (Real.pi : ℂ) * I * (x.re : ℂ) * g x) (v : ℂ) :
    HasLineDerivAt ℝ (fourier g) (fourier f v) v 1 := by
  show HasDerivAt (fun t : ℝ => fourier g (v + t • (1 : ℂ))) (fourier f v) 0
  simp only [Complex.real_smul, mul_one, LocalFactor.ComplexTate.fourier_apply]
  set F : ℝ → ℂ → ℂ := fun t x => traceChar (x * (v + (t : ℂ))) * g x with hF
  set F' : ℝ → ℂ → ℂ := fun t x =>
    4 * (Real.pi : ℂ) * I * (x.re : ℂ) * traceChar (x * (v + (t : ℂ))) * g x with hF'
  have hcont : ∀ t : ℝ, Continuous fun x : ℂ => traceChar (x * (v + (t : ℂ))) := fun t =>
    continuous_traceChar.comp (continuous_id.mul continuous_const)
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (F t) measure := fun t =>
    ((hcont t).mul g.continuous).aestronglyMeasurable
  have hint : Integrable (F 0) measure :=
    (integrable_schwartz g).bdd_mul (c := 1) (hcont 0).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_traceChar _).le)
  have hmeas' : AEStronglyMeasurable (F' 0) measure :=
    (((continuous_const.mul (continuous_ofReal.comp continuous_re)).mul (hcont 0)).mul
      g.continuous).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂measure, ∀ t ∈ (univ : Set ℝ), ‖F' t x‖ ≤ ‖f x‖ :=
    Eventually.of_forall fun x t _ => by
      simp only [hF', hfg x, norm_mul, norm_traceChar, mul_one, le_refl]
  have hdiff : ∀ᵐ x ∂measure, ∀ t ∈ (univ : Set ℝ), HasDerivAt (F · x) (F' t x) t :=
    Eventually.of_forall fun x t _ => (hasDerivAt_traceChar_line x v t).mul_const (g x)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure)
    (x₀ := (0 : ℝ)) univ_mem (Eventually.of_forall hmeas) hint hmeas' hbound
    (integrable_schwartz f).norm hdiff
  refine key.2.congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hF', hfg x, Complex.ofReal_zero, add_zero]
  ring

/-- Fubini for the Fourier transform against an integrable function. -/
theorem integral_fourier_mul (g : 𝓢(ℂ, ℂ)) {φ : ℂ → ℂ} (hφ : Integrable φ measure) :
    ∫ v, fourier g v * φ v ∂measure = ∫ x, g x * transform φ x ∂measure := by
  simp only [LocalFactor.ComplexTate.fourier_apply, transform]
  simp_rw [← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    ring
  · have hprod := hφ.mul_prod (integrable_schwartz g)
    refine (hprod.bdd_mul (f := fun p : ℂ × ℂ => traceChar (p.2 * p.1)) (c := 1)
      (continuous_traceChar.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun p => (norm_traceChar _).le)).congr
      (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry_def]
    ring

/-! ## The Tate identity for the kernel -/

/-- The constant of the local functional equation of the kernel. -/
def gammaFactor (d : ℤ) (σ : ℂ) : ℂ :=
  I ^ d.natAbs * Gammaℂ (σ + (d.natAbs : ℂ) / 2) / Gammaℂ (1 - σ + (d.natAbs : ℂ) / 2)

/-- The Tate identity in the form `∫ (𝓕 f) K = γ ∫ f K̃`. -/
theorem zeta_fourier_eq (f : 𝓢(ℂ, ℂ)) (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re) (hσ1 : σ.re < 1) :
    zeta (fourier f) d σ = gammaFactor d σ * zeta f (-d) (1 - σ) := by
  have hu0 : 0 < (1 - σ).re := by rw [sub_re, one_re]; linarith
  have hu1 : (1 - σ).re < 1 := by rw [sub_re, one_re]; linarith
  have h := zeta_fourier_mul_Gammaℂ f (-d) hu0 hu1
  simp only [shift, neg_neg, sub_sub_cancel, Int.natAbs_neg] at h
  have hΓ : Gammaℂ (1 - σ + (d.natAbs : ℂ) / 2) ≠ 0 := by
    rw [Gammaℂ_def]
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
    refine mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hπ)))
      (Gamma_ne_zero_of_re_pos ?_)
    simp only [add_re, div_ofNat_re, natCast_re]
    positivity
  rw [gammaFactor, div_mul_eq_mul_div, eq_div_iff hΓ]
  linear_combination h

/-! ## Continuity of the kernel away from the origin -/

theorem continuousAt_kernel {v : ℂ} (hv : v ≠ 0) (d : ℤ) (σ : ℂ) :
    ContinuousAt (kernel d σ) v := by
  have hev : (fun w => w ^ d * ((‖w‖ ^ 2 : ℝ) : ℂ) ^ (σ - 1 - (d : ℂ) / 2)) =ᶠ[𝓝 v]
      kernel d σ := by
    filter_upwards [continuousAt_id.eventually_ne hv] with w hw
    exact (kernel_eq_of_ne hw d σ).symm
  have hslit : ((‖v‖ ^ 2 : ℝ) : ℂ) ∈ slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr (pow_pos (norm_pos_iff.mpr hv) 2)
  refine ContinuousAt.congr ?_ hev
  exact (continuousAt_id.zpow₀ d (Or.inl hv)).mul
    (ContinuousAt.cpow (by fun_prop) continuousAt_const hslit)

theorem continuousOn_kernel (d : ℤ) (σ : ℂ) : ContinuousOn (kernel d σ) {v | v ≠ 0} :=
  fun _ hv => (continuousAt_kernel hv d σ).continuousWithinAt

/-! ## The cutoff -/

/-- A smooth bump on `ℂ`, equal to `1` on the closed unit disc and vanishing outside the open
disc of radius `2`. -/
def cutoffBump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The complex-valued cutoff. -/
def cutoff (v : ℂ) : ℂ := ((cutoffBump : ℂ → ℝ) v : ℂ)

/-- The real derivative of the cutoff in the direction `1`. -/
def cutoffDeriv (v : ℂ) : ℂ := ((fderiv ℝ (cutoffBump : ℂ → ℝ) v) 1 : ℂ)

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  ofRealCLM.contDiff.comp cutoffBump.contDiff

theorem hasCompactSupport_cutoff : HasCompactSupport cutoff :=
  cutoffBump.hasCompactSupport.comp_left Complex.ofReal_zero

theorem contDiff_cutoffDeriv : ContDiff ℝ ∞ cutoffDeriv := by
  have h : ContDiff ℝ ∞ (fun v => (fderiv ℝ (cutoffBump : ℂ → ℝ) v) 1) :=
    (contDiff_infty_iff_fderiv.mp cutoffBump.contDiff).2.clm_apply contDiff_const
  exact ofRealCLM.contDiff.comp h

theorem hasCompactSupport_cutoffDeriv : HasCompactSupport cutoffDeriv :=
  (cutoffBump.hasCompactSupport.fderiv_apply (𝕜 := ℝ) 1).comp_left Complex.ofReal_zero

theorem cutoff_eq_one {v : ℂ} (hv : ‖v‖ ≤ 1) : cutoff v = 1 := by
  rw [cutoff, cutoffBump.one_of_mem_closedBall (by simpa [cutoffBump] using hv)]
  simp

theorem norm_one_sub_cutoff_le (v : ℂ) : ‖1 - cutoff v‖ ≤ 1 := by
  have h0 := cutoffBump.nonneg' v
  have h1 : (cutoffBump : ℂ → ℝ) v ≤ 1 := cutoffBump.le_one
  rw [cutoff, show (1 : ℂ) - ((cutoffBump : ℂ → ℝ) v : ℂ) =
    ((1 - (cutoffBump : ℂ → ℝ) v : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  linarith

theorem cutoffDeriv_eq_zero {v : ℂ} (hv : ‖v‖ < 1) : cutoffDeriv v = 0 := by
  have h : (cutoffBump : ℂ → ℝ) =ᶠ[𝓝 v] fun _ => (1 : ℝ) :=
    cutoffBump.eventuallyEq_one_of_mem_ball (by simpa [cutoffBump] using hv)
  rw [cutoffDeriv, h.fderiv_eq]
  simp

theorem hasDerivAt_cutoff (x : ℂ) :
    HasDerivAt (fun t : ℝ => cutoff (x + (t : ℂ))) (cutoffDeriv x) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => x + (t : ℂ)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add x
  have hf : HasFDerivAt (cutoffBump : ℂ → ℝ) (fderiv ℝ (cutoffBump : ℂ → ℝ) (x + ((0 : ℝ) : ℂ)))
      (x + ((0 : ℝ) : ℂ)) :=
    ((cutoffBump.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have h := (hf.comp_hasDerivAt (0 : ℝ) hpath).ofReal_comp
  simpa [cutoffDeriv, cutoff, Function.comp_def] using h

/-- The cutoff as a Schwartz function. -/
def cutoffSchwartz : 𝓢(ℂ, ℂ) := hasCompactSupport_cutoff.toSchwartzMap contDiff_cutoff

/-- The derivative of the cutoff as a Schwartz function. -/
def cutoffDerivSchwartz : 𝓢(ℂ, ℂ) :=
  hasCompactSupport_cutoffDeriv.toSchwartzMap contDiff_cutoffDeriv

/-! ## The two parts of the kernel -/

/-- The part of the kernel near the origin. -/
def near (d : ℤ) (σ : ℂ) (v : ℂ) : ℂ := cutoff v * kernel d σ v

/-- The part of the kernel away from the origin. -/
def far (d : ℤ) (σ : ℂ) (v : ℂ) : ℂ := (1 - cutoff v) * kernel d σ v

/-- The derivative of `far d σ` in the direction `1`. -/
def farDeriv (d : ℤ) (σ : ℂ) (v : ℂ) : ℂ :=
  -cutoffDeriv v * kernel d σ v + (1 - cutoff v) * kernelDeriv d σ v

theorem near_add_far (d : ℤ) (σ v : ℂ) : near d σ v + far d σ v = kernel d σ v := by
  unfold near far
  ring

theorem integrable_near (d : ℤ) {σ : ℂ} (hσ : 0 < σ.re) : Integrable (near d σ) measure :=
  (integrable_integrand cutoffSchwartz d hσ).congr
    (Eventually.of_forall fun v => by rw [integrand_eq]; rfl)

theorem far_eq_zero {v : ℂ} (hv : ‖v‖ ≤ 1) (d : ℤ) (σ : ℂ) : far d σ v = 0 := by
  rw [far, cutoff_eq_one hv, sub_self, zero_mul]

theorem norm_far_le (d : ℤ) {σ : ℂ} (hσ : σ.re ≤ 1) (v : ℂ) : ‖far d σ v‖ ≤ 1 := by
  rcases le_or_gt ‖v‖ 1 with hv | hv
  · rw [far_eq_zero hv]; simp
  · have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [far, norm_mul, norm_kernel hv0]
    calc ‖1 - cutoff v‖ * ‖v‖ ^ (2 * σ.re - 2) ≤ 1 * 1 := by
          refine mul_le_mul (norm_one_sub_cutoff_le v) ?_ (by positivity) zero_le_one
          exact Real.rpow_le_one_of_one_le_of_nonpos hv.le (by linarith)
      _ = 1 := one_mul 1

theorem measurable_far (d : ℤ) (σ : ℂ) : Measurable (far d σ) :=
  (contDiff_cutoff.continuous.measurable.const_sub 1).mul (measurable_kernel d σ)

theorem measurable_farDeriv (d : ℤ) (σ : ℂ) : Measurable (farDeriv d σ) :=
  (contDiff_cutoffDeriv.continuous.measurable.neg.mul (measurable_kernel d σ)).add
    ((contDiff_cutoff.continuous.measurable.const_sub 1).mul (measurable_kernelDeriv d σ))

private theorem rpow_neg_le_two_mul {x p : ℝ} (hx : 1 ≤ x) (hp : 0 ≤ p) :
    x ^ (-p) ≤ 2 ^ p * (1 + x) ^ (-p) := by
  have hx0 : 0 < x := by linarith
  have h1 : (2 * x) ^ (-p) ≤ (1 + x) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have h2 : (2 * x) ^ (-p) = 2 ^ (-p) * x ^ (-p) :=
    Real.mul_rpow (by norm_num) hx0.le
  have h3 : (2 : ℝ) ^ p * 2 ^ (-p) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc x ^ (-p) = 2 ^ p * (2 * x) ^ (-p) := by
        rw [h2, ← mul_assoc, h3, one_mul]
    _ ≤ 2 ^ p * (1 + x) ^ (-p) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem integrable_farDeriv (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re) (hσ1 : σ.re < 1 / 2) :
    Integrable (farDeriv d σ) measure := by
  have h1 : Integrable (fun v => -cutoffDeriv v * kernel d σ v) measure :=
    (integrable_integrand cutoffDerivSchwartz d hσ0).neg.congr
      (Eventually.of_forall fun v => by
        simp only [Pi.neg_apply, integrand_eq, neg_mul]; rfl)
  set p : ℝ := 3 - 2 * σ.re with hp
  set C : ℝ := ‖(d : ℂ)‖ + ‖2 * σ - 2 - d‖
  have hfin : (Module.finrank ℝ ℂ : ℝ) < p := by
    rw [Complex.finrank_real_complex]; push_cast; linarith
  have hmaj : Integrable (fun v : ℂ => C * (2 ^ p * (1 + ‖v‖) ^ (-p))) measure :=
    ((integrable_one_add_norm hfin).const_mul (2 ^ p)).const_mul C
  have h2 : Integrable (fun v => (1 - cutoff v) * kernelDeriv d σ v) measure := by
    refine hmaj.mono' ((contDiff_cutoff.continuous.measurable.const_sub 1).mul
      (measurable_kernelDeriv d σ)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rcases le_or_gt ‖v‖ 1 with hv | hv
    · rw [cutoff_eq_one hv, sub_self, zero_mul, norm_zero]
      have : 0 ≤ C := by positivity
      positivity
    · have hv0 : v ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [norm_mul]
      calc ‖1 - cutoff v‖ * ‖kernelDeriv d σ v‖ ≤ 1 * (C * ‖v‖ ^ (2 * σ.re - 3)) :=
            mul_le_mul (norm_one_sub_cutoff_le v) (norm_kernelDeriv_le hv0 d σ)
              (norm_nonneg _) zero_le_one
        _ = C * ‖v‖ ^ (-p) := by rw [one_mul, hp, neg_sub]
        _ ≤ C * (2 ^ p * (1 + ‖v‖) ^ (-p)) :=
            mul_le_mul_of_nonneg_left (rpow_neg_le_two_mul hv.le (by linarith))
              (by positivity)
  exact (h1.add h2).congr (Eventually.of_forall fun v => rfl)

/-- `farDeriv` is the derivative of `far` in the direction `1`. -/
theorem hasLineDerivAt_far (d : ℤ) (σ : ℂ) (x : ℂ) :
    HasLineDerivAt ℝ (far d σ) (farDeriv d σ x) x 1 := by
  show HasDerivAt (fun t : ℝ => far d σ (x + t • (1 : ℂ))) (farDeriv d σ x) 0
  simp only [Complex.real_smul, mul_one]
  rcases eq_or_ne x 0 with rfl | hx
  · have hc : Continuous fun t : ℝ => ‖(0 : ℂ) + (t : ℂ)‖ := by fun_prop
    have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖(0 : ℂ) + (t : ℂ)‖ < 1 :=
      hc.continuousAt.eventually_lt continuousAt_const (by simp)
    have hev : (fun t : ℝ => far d σ (0 + (t : ℂ))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
      filter_upwards [hsmall] with t ht
      exact far_eq_zero ht.le d σ
    have hval : farDeriv d σ 0 = 0 := by
      rw [farDeriv, kernel_zero, cutoff_eq_one (by simp), sub_self, mul_zero, zero_mul,
        add_zero]
    rw [hval]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev
  · have h := ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub (hasDerivAt_cutoff x)).mul
      (hasDerivAt_kernel hx d σ)
    convert h using 1
    · funext t
      simp only [far, Pi.mul_apply, Pi.sub_apply]
    · simp only [farDeriv, Pi.sub_apply, Complex.ofReal_zero, add_zero, zero_sub]

/-! ## Integration by parts against a Fourier transform -/

theorem norm_fourier_le (g : 𝓢(ℂ, ℂ)) (y : ℂ) : ‖fourier g y‖ ≤ ∫ x, ‖g x‖ ∂measure := by
  rw [LocalFactor.ComplexTate.fourier_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext v
  rw [norm_mul, norm_traceChar, one_mul]

theorem integral_fourier_mul_far (g f : 𝓢(ℂ, ℂ))
    (hfg : ∀ x, f x = 4 * (Real.pi : ℂ) * I * (x.re : ℂ) * g x) (d : ℤ) {σ : ℂ}
    (hσ0 : 0 < σ.re) (hσ1 : σ.re < 1 / 2) :
    ∫ v, fourier f v * far d σ v ∂measure = -∫ v, fourier g v * farDeriv d σ v ∂measure := by
  have hσ1' : σ.re ≤ 1 := by linarith
  have hfar_bdd : ∀ᵐ v ∂measure, ‖far d σ v‖ ≤ 1 :=
    Eventually.of_forall (norm_far_le d hσ1')
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := measure)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := far d σ) (f' := farDeriv d σ)
    (g := fun v => fourier g v) (g' := fun v => fourier f v) (v := 1)
    ((integrable_farDeriv d hσ0 hσ1).mul_bdd (fourier g).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => norm_fourier_le g y))
    ((integrable_schwartz (fourier f)).bdd_mul (measurable_far d σ).aestronglyMeasurable
      hfar_bdd)
    ((integrable_schwartz (fourier g)).bdd_mul (measurable_far d σ).aestronglyMeasurable
      hfar_bdd)
    (fun x _ => hasLineDerivAt_far d σ x) (fun x _ => hasLineDerivAt_fourier g f hfg x)
  simp only [ContinuousLinearMap.mul_apply'] at h
  simp_rw [mul_comm (fourier f _), mul_comm (fourier g _)]
  exact h

/-! ## The regularized Fourier transform of the kernel -/

/-- The function `4πi Re z · (𝓕(near) z - γ K̃ z) - 𝓕(farDeriv) z`, whose vanishing away from the
origin is the regularized form of the identity `𝓕 K = γ K̃`. -/
def defect (d : ℤ) (σ : ℂ) (z : ℂ) : ℂ :=
  4 * (Real.pi : ℂ) * I * (z.re : ℂ) *
      (transform (near d σ) z - gammaFactor d σ * kernel (-d) (1 - σ) z) -
    transform (farDeriv d σ) z

private theorem integral_smul_defect (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re) (hσ1 : σ.re < 1 / 2)
    (g : ℂ → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∫ x, g x • defect d σ x ∂measure = 0 := by
  have hg₀c : HasCompactSupport (fun x : ℂ => (g x : ℂ)) := hgc.comp_left Complex.ofReal_zero
  have hg₀d : ContDiff ℝ ∞ (fun x : ℂ => (g x : ℂ)) := ofRealCLM.contDiff.comp hg
  set g₀ : 𝓢(ℂ, ℂ) := hg₀c.toSchwartzMap hg₀d with hg₀def
  have hf₀c : HasCompactSupport
      (fun x : ℂ => 4 * (Real.pi : ℂ) * I * (x.re : ℂ) * (g x : ℂ)) := hg₀c.mul_left
  have hf₀d : ContDiff ℝ ∞ (fun x : ℂ => 4 * (Real.pi : ℂ) * I * (x.re : ℂ) * (g x : ℂ)) := by
    have h1 : ContDiff ℝ ∞ (fun x : ℂ => (x.re : ℂ)) := ofRealCLM.contDiff.comp reCLM.contDiff
    exact (contDiff_const.mul h1).mul hg₀d
  set f₀ : 𝓢(ℂ, ℂ) := hf₀c.toSchwartzMap hf₀d with hf₀def
  have hg₀ : ∀ x, g₀ x = (g x : ℂ) := fun x => rfl
  have hf₀ : ∀ x, f₀ x = 4 * (Real.pi : ℂ) * I * (x.re : ℂ) * g₀ x := fun x => rfl
  have hT := zeta_fourier_eq f₀ d hσ0 (by linarith)
  simp only [zeta, integrand_eq] at hT
  have hK : ∫ v, fourier f₀ v * kernel d σ v ∂measure =
      ∫ v, fourier f₀ v * near d σ v ∂measure + ∫ v, fourier f₀ v * far d σ v ∂measure := by
    rw [← integral_add]
    · refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [← near_add_far d σ v]
      ring
    · exact (integrable_near d hσ0).bdd_mul (fourier f₀).continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => norm_fourier_le f₀ y)
    · exact (integrable_schwartz (fourier f₀)).mul_bdd
        (measurable_far d σ).aestronglyMeasurable
        (Eventually.of_forall (norm_far_le d (by linarith)))
  have h1 := integral_fourier_mul f₀ (integrable_near d hσ0)
  have h2 := integral_fourier_mul_far g₀ f₀ hf₀ d hσ0 hσ1
  have h3 := integral_fourier_mul g₀ (integrable_farDeriv d hσ0 hσ1)
  have i1 : Integrable (fun x => f₀ x * transform (near d σ) x) measure :=
    (integrable_schwartz f₀).mul_bdd
      (continuous_transform (integrable_near d hσ0)).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_transform_le x)
  have hσ' : 0 < (1 - σ).re := by rw [sub_re, one_re]; linarith
  have i2 : Integrable (fun x => f₀ x * kernel (-d) (1 - σ) x) measure :=
    (integrable_integrand f₀ (-d) hσ').congr
      (Eventually.of_forall fun x => integrand_eq _ _ _ _)
  have i3 : Integrable (fun x => g₀ x * transform (farDeriv d σ) x) measure :=
    (integrable_schwartz g₀).mul_bdd
      (continuous_transform (integrable_farDeriv d hσ0 hσ1)).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_transform_le x)
  have hpt : (fun x => g x • defect d σ x) = fun x =>
      (f₀ x * transform (near d σ) x - gammaFactor d σ * (f₀ x * kernel (-d) (1 - σ) x)) -
        g₀ x * transform (farDeriv d σ) x := by
    funext x
    rw [hf₀, hg₀, defect, Complex.real_smul]
    ring
  have i12 : Integrable (fun x => f₀ x * transform (near d σ) x -
      gammaFactor d σ * (f₀ x * kernel (-d) (1 - σ) x)) measure := i1.sub (i2.const_mul _)
  rw [hpt, integral_sub i12 i3, integral_sub i1 (i2.const_mul _),
    integral_const_mul, ← h1, ← h3]
  linear_combination hT - hK - h2

/-- The regularized identity `4πi Re z (𝓕(near) z - γ K̃ z) = 𝓕(farDeriv) z` for `z ≠ 0`. -/
theorem defect_eq_zero (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re) (hσ1 : σ.re < 1 / 2) {z : ℂ}
    (hz : z ≠ 0) : defect d σ z = 0 := by
  set U : Set ℂ := {v | v ≠ 0} with hUdef
  have hU : IsOpen U := isOpen_compl_singleton
  have hcont : ContinuousOn (defect d σ) U := by
    have ht1 := (continuous_transform (integrable_near d hσ0)).continuousOn (s := U)
    have ht2 := (continuous_transform (integrable_farDeriv d hσ0 hσ1)).continuousOn (s := U)
    have hk := continuousOn_kernel (-d) (1 - σ)
    have hre : ContinuousOn (fun z : ℂ => (z.re : ℂ)) U :=
      (continuous_ofReal.comp continuous_re).continuousOn
    exact ((continuousOn_const.mul hre).mul (ht1.sub (continuousOn_const.mul hk))).sub ht2
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := measure)
    (hcont.locallyIntegrableOn hU.measurableSet)
    (fun g hg hgc _ => integral_smul_defect d hσ0 hσ1 g hg hgc)
  have hrestr : defect d σ =ᵐ[measure.restrict U] fun _ => 0 :=
    (ae_restrict_iff' hU.measurableSet).mpr hae
  exact Measure.eqOn_open_of_ae_eq hrestr hU hcont continuousOn_const hz

/-- **The regularized Fourier transform of the kernel at `1`.** -/
theorem transform_near_sub_transform_farDeriv (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re)
    (hσ1 : σ.re < 1 / 2) :
    transform (near d σ) 1 - transform (farDeriv d σ) 1 / (4 * (Real.pi : ℂ) * I) =
      gammaFactor d σ := by
  have h := defect_eq_zero d hσ0 hσ1 one_ne_zero
  have hK : kernel (-d) (1 - σ) 1 = 1 := by simp [kernel, direction]
  rw [defect, hK, one_re, ofReal_one, mul_one, mul_one, sub_eq_zero] at h
  have hc : (4 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← h, mul_div_cancel_left₀ _ hc]
  ring

/-! ## The fiber identity -/

theorem traceChar_add (a b : ℂ) : traceChar (a + b) = traceChar a * traceChar b := by
  simp only [traceChar, add_re, ofReal_add, mul_add, Complex.exp_add]

private theorem rpow_neg_le_of_le_two_mul {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : y ≤ 2 * x) (hp : 0 ≤ p) : x ^ (-p) ≤ 2 ^ p * y ^ (-p) := by
  have h1 : (2 * x) ^ (-p) ≤ y ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hy hxy (by linarith)
  have h2 : (2 * x) ^ (-p) = 2 ^ (-p) * x ^ (-p) := Real.mul_rpow (by norm_num) hx.le
  have h3 : (2 : ℝ) ^ p * 2 ^ (-p) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc x ^ (-p) = 2 ^ p * (2 * x) ^ (-p) := by rw [h2, ← mul_assoc, h3, one_mul]
    _ ≤ 2 ^ p * y ^ (-p) := mul_le_mul_of_nonneg_left h1 (by positivity)

section Fiber

variable {φ φ' : ℂ → ℂ}

/-- A line derivative in the direction `1` at every point, as a derivative along a line. -/
theorem hasDerivAt_line_of_hasLineDerivAt (hder : ∀ y, HasLineDerivAt ℝ φ (φ' y) y 1)
    (x : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + (s : ℂ))) (φ' (x + (t : ℂ))) t := by
  have h : HasDerivAt (fun s : ℝ => φ (x + (t : ℂ) + (s : ℂ))) (φ' (x + (t : ℂ))) 0 := by
    have := hder (x + (t : ℂ))
    unfold HasLineDerivAt at this
    simpa only [Complex.real_smul, mul_one] using this
  have h2 : HasDerivAt (fun s : ℝ => φ (x + (t : ℂ) + ((s - t : ℝ) : ℂ))) (φ' (x + (t : ℂ))) t :=
    HasDerivAt.comp_sub_const (f := fun s : ℝ => φ (x + (t : ℂ) + (s : ℂ))) t t
      (by rw [sub_self]; exact h)
  have hfun : (fun s : ℝ => φ (x + (t : ℂ) + ((s - t : ℝ) : ℂ))) =
      fun s : ℝ => φ (x + (s : ℂ)) := by
    funext s
    congr 1
    push_cast
    ring
  rwa [hfun] at h2

theorem hasLineDerivAt_comp_add (hder : ∀ y, HasLineDerivAt ℝ φ (φ' y) y 1) (y x : ℂ) :
    HasLineDerivAt ℝ (fun v => φ (y + v)) (φ' (y + x)) x 1 := by
  have := hder (y + x)
  unfold HasLineDerivAt at this ⊢
  simpa only [add_assoc] using this

theorem integrable_comp_add {ψ : ℂ → ℂ} (hψ : Integrable ψ measure) (y : ℂ) :
    Integrable (fun v => ψ (y + v)) measure :=
  (hψ.comp_add_right y).congr (Eventually.of_forall fun v => by simp only [add_comm])

theorem integrable_of_decay {ψ : ℂ → ℂ} (hψ : Continuous ψ) {C p : ℝ} (hp : 2 < p)
    (hb : ∀ y, ‖ψ y‖ ≤ C * (1 + ‖y‖) ^ (-p)) : Integrable ψ measure := by
  have hfin : (Module.finrank ℝ ℂ : ℝ) < p := by
    rw [Complex.finrank_real_complex]; push_cast; linarith
  exact ((integrable_one_add_norm hfin).const_mul C).mono' hψ.aestronglyMeasurable
    (Eventually.of_forall hb)

theorem norm_le_of_decay {ψ : ℂ → ℂ} {C p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ y, ‖ψ y‖ ≤ C * (1 + ‖y‖) ^ (-p)) (y : ℂ) : ‖ψ y‖ ≤ max C 0 := by
  have h1 : (1 + ‖y‖) ^ (-p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
  have h0 : 0 ≤ (1 + ‖y‖) ^ (-p) := by positivity
  calc ‖ψ y‖ ≤ C * (1 + ‖y‖) ^ (-p) := hb y
    _ ≤ max C 0 * (1 + ‖y‖) ^ (-p) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = max C 0 := mul_one _

/-- The kernel against a translate of a bounded integrable continuous function is integrable. -/
theorem integrable_kernel_mul_comp_add (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re) (hσ1 : σ.re ≤ 1)
    {ψ : ℂ → ℂ} (hψc : Continuous ψ) (hψi : Integrable ψ measure) {M : ℝ}
    (hψb : ∀ y, ‖ψ y‖ ≤ M) (y : ℂ) :
    Integrable (fun v => kernel d σ v * ψ (y + v)) measure := by
  have h1 : Integrable (fun v => near d σ v * ψ (y + v)) measure :=
    (integrable_near d hσ0).mul_bdd
      (hψc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun v => hψb _)
  have h2 : Integrable (fun v => far d σ v * ψ (y + v)) measure :=
    (integrable_comp_add hψi y).bdd_mul (measurable_far d σ).aestronglyMeasurable
      (Eventually.of_forall (norm_far_le d hσ1))
  refine (h1.add h2).congr (Eventually.of_forall fun v => ?_)
  show near d σ v * ψ (y + v) + far d σ v * ψ (y + v) = kernel d σ v * ψ (y + v)
  rw [← near_add_far d σ v]
  ring

/-- **Differentiation of the kernel convolution.** -/
theorem hasLineDerivAt_kernel_conv (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re) (hσ1 : σ.re ≤ 1)
    (hφc : Continuous φ) (hφ'c : Continuous φ') (hder : ∀ y, HasLineDerivAt ℝ φ (φ' y) y 1)
    {C p : ℝ} (hp : 2 < p) (hφb : ∀ y, ‖φ y‖ ≤ C * (1 + ‖y‖) ^ (-p))
    (hφ'b : ∀ y, ‖φ' y‖ ≤ C * (1 + ‖y‖) ^ (-p)) (y : ℂ) :
    HasLineDerivAt ℝ (fun y => ∫ v, kernel d σ v * φ (y + v) ∂measure)
      (∫ v, kernel d σ v * φ' (y + v) ∂measure) y 1 := by
  unfold HasLineDerivAt
  simp only [Complex.real_smul, mul_one]
  have hfun : (fun t : ℝ => ∫ v, kernel d σ v * φ (y + (t : ℂ) + v) ∂measure) =
      fun t : ℝ => ∫ v, kernel d σ v * φ (y + v + (t : ℂ)) ∂measure := by
    funext t
    congr 1
    funext v
    rw [add_right_comm]
  rw [hfun]
  have hfin : (Module.finrank ℝ ℂ : ℝ) < p := by
    rw [Complex.finrank_real_complex]; push_cast; linarith
  set w : ℂ → ℂ := fun u => (((1 + ‖u‖) ^ (-p) : ℝ) : ℂ) with hwdef
  have hwc : Continuous w :=
    continuous_ofReal.comp ((continuous_const.add continuous_norm).rpow_const
      fun u => Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg u)).ne')
  have hwi : Integrable w measure := (integrable_one_add_norm hfin).ofReal
  have hwb : ∀ u, ‖w u‖ ≤ 1 := fun u => by
    rw [hwdef, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg u]) (by linarith)
  have hKw := integrable_kernel_mul_comp_add d hσ0 hσ1 hwc hwi hwb y
  have hφi := integrable_of_decay hφc hp hφb
  have hφB := norm_le_of_decay (by linarith) hφb
  have hcomp : ∀ (ψ : ℂ → ℂ), Continuous ψ → ∀ t : ℝ,
      AEStronglyMeasurable (fun v => kernel d σ v * ψ (y + v + (t : ℂ))) measure :=
    fun ψ hψ t => (measurable_kernel d σ).aestronglyMeasurable.mul
      (hψ.comp ((continuous_const.add continuous_id).add continuous_const)).aestronglyMeasurable
  have hint0 : Integrable (fun v => kernel d σ v * φ (y + v + ((0 : ℝ) : ℂ))) measure :=
    (integrable_kernel_mul_comp_add d hσ0 hσ1 hφc hφi hφB y).congr
      (Eventually.of_forall fun v => by simp only [ofReal_zero, add_zero])
  have hbound : ∀ᵐ v ∂measure, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖kernel d σ v * φ' (y + v + (t : ℂ))‖ ≤
        C * 2 ^ p * ‖kernel d σ v * w (y + v)‖ := by
    refine Eventually.of_forall fun v t ht => ?_
    have ht' : |t| < 1 := by simpa [Real.dist_eq] using ht
    have hpeetre : (1 + ‖y + v + (t : ℂ)‖) ^ (-p) ≤ 2 ^ p * (1 + ‖y + v‖) ^ (-p) := by
      refine rpow_neg_le_of_le_two_mul (by positivity) (by positivity) ?_ (by linarith)
      have h1 : ‖y + v‖ ≤ ‖y + v + (t : ℂ)‖ + |t| := by
        calc ‖y + v‖ = ‖(y + v + (t : ℂ)) - (t : ℂ)‖ := by ring_nf
          _ ≤ ‖y + v + (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
          _ = ‖y + v + (t : ℂ)‖ + |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg (y + v + (t : ℂ))]
    have hC : 0 ≤ C := by
      have := (norm_nonneg _).trans (hφ'b 0)
      have hpos : (0 : ℝ) < (1 + ‖(0 : ℂ)‖) ^ (-p) := by positivity
      nlinarith
    rw [norm_mul, norm_mul, hwdef]
    simp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖kernel d σ v‖ * ‖φ' (y + v + (t : ℂ))‖
        ≤ ‖kernel d σ v‖ * (C * (2 ^ p * (1 + ‖y + v‖) ^ (-p))) :=
          mul_le_mul_of_nonneg_left ((hφ'b _).trans
            (mul_le_mul_of_nonneg_left hpeetre hC)) (norm_nonneg _)
      _ = C * 2 ^ p * (‖kernel d σ v‖ * (1 + ‖y + v‖) ^ (-p)) := by ring
  have hdiff : ∀ᵐ v ∂measure, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => kernel d σ v * φ (y + v + (t : ℂ)))
        (kernel d σ v * φ' (y + v + (t : ℂ))) t :=
    Eventually.of_forall fun v t _ =>
      (hasDerivAt_line_of_hasLineDerivAt hder (y + v) t).const_mul (kernel d σ v)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := measure) (x₀ := (0 : ℝ))
    (Metric.ball_mem_nhds 0 one_pos) (Eventually.of_forall (hcomp φ hφc)) hint0
    (hcomp φ' hφ'c 0) hbound (hKw.norm.const_mul _) hdiff
  convert key.2 using 2
  funext v
  simp only [ofReal_zero, add_zero]

/-- Integration by parts for the far part of the kernel against a translate. -/
theorem integral_far_mul_comp_add (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re) (hσ1 : σ.re < 1 / 2)
    (hφc : Continuous φ) (hder : ∀ y, HasLineDerivAt ℝ φ (φ' y) y 1)
    (hφi : Integrable φ measure) (hφ'i : Integrable φ' measure) {M : ℝ}
    (hφb : ∀ y, ‖φ y‖ ≤ M) (y : ℂ) :
    ∫ v, far d σ v * φ' (y + v) ∂measure = -∫ v, farDeriv d σ v * φ (y + v) ∂measure := by
  have hfar_bdd : ∀ᵐ v ∂measure, ‖far d σ v‖ ≤ 1 :=
    Eventually.of_forall (norm_far_le d (by linarith))
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := measure)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := far d σ) (f' := farDeriv d σ)
    (g := fun v => φ (y + v)) (g' := fun v => φ' (y + v)) (v := 1)
    ((integrable_farDeriv d hσ0 hσ1).mul_bdd
      (hφc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun v => hφb _))
    ((integrable_comp_add hφ'i y).bdd_mul (measurable_far d σ).aestronglyMeasurable hfar_bdd)
    ((integrable_comp_add hφi y).bdd_mul (measurable_far d σ).aestronglyMeasurable hfar_bdd)
    (fun x _ => hasLineDerivAt_far d σ x) (fun x _ => hasLineDerivAt_comp_add hder y x)
  simpa only [ContinuousLinearMap.mul_apply'] using h

/-- The integrand `(y, v) ↦ L v ψ (y + v)` of a convolution is integrable on the product. -/
theorem integrable_prod_mul_comp_add {L ψ : ℂ → ℂ} (hL : Integrable L measure)
    (hψc : Continuous ψ) (hψ : Integrable ψ measure) :
    Integrable (fun q : ℂ × ℂ => L q.2 * ψ (q.1 + q.2)) (measure.prod measure) := by
  have hmeas : AEStronglyMeasurable (fun q : ℂ × ℂ => L q.2 * ψ (q.1 + q.2))
      (measure.prod measure) :=
    (hL.aestronglyMeasurable.comp_snd (μ := measure)).mul
      (hψc.comp continuous_add).aestronglyMeasurable
  refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun v => ?_, ?_⟩
  · exact (hψ.comp_add_right v).const_mul (L v)
  · refine (hL.norm.mul_const (∫ u, ‖ψ u‖ ∂measure)).congr (Eventually.of_forall fun v => ?_)
    have htr := integral_add_right_eq_self (μ := measure) (fun u => ‖ψ u‖) v
    simp only [norm_mul]
    rw [integral_const_mul, htr]

/-- Fubini for the character against a convolution. -/
theorem integral_traceChar_neg_mul_conv {L ψ : ℂ → ℂ} (hL : Integrable L measure)
    (hψc : Continuous ψ) (hψ : Integrable ψ measure) :
    ∫ y, traceChar (-y) * ∫ v, L v * ψ (y + v) ∂measure ∂measure =
      transform L 1 * ∫ w, traceChar (-w) * ψ w ∂measure := by
  have hprod' : Integrable (fun q : ℂ × ℂ => traceChar (-q.1) * (L q.2 * ψ (q.1 + q.2)))
      (measure.prod measure) :=
    (integrable_prod_mul_comp_add hL hψc hψ).bdd_mul
      (f := fun q : ℂ × ℂ => traceChar (-q.1)) (c := 1)
      (continuous_traceChar.comp continuous_fst.neg).aestronglyMeasurable
      (Eventually.of_forall fun q => (norm_traceChar _).le)
  have hlhs : ∫ y, traceChar (-y) * ∫ v, L v * ψ (y + v) ∂measure ∂measure =
      ∫ y, ∫ v, traceChar (-y) * (L v * ψ (y + v)) ∂measure ∂measure := by
    congr 1
    funext y
    rw [← integral_const_mul]
  rw [hlhs, integral_integral_swap (f := fun y v => traceChar (-y) * (L v * ψ (y + v))) hprod']
  have hinner : ∀ v, ∫ y, traceChar (-y) * (L v * ψ (y + v)) ∂measure =
      L v * traceChar v * ∫ w, traceChar (-w) * ψ w ∂measure := by
    intro v
    have htr := integral_add_right_eq_self (μ := measure) (fun w => traceChar (-w) * ψ w) v
    rw [← htr, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hc : traceChar (-y) = traceChar v * traceChar (-(y + v)) := by
      rw [← traceChar_add]; congr 1; ring
    show traceChar (-y) * (L v * ψ (y + v)) =
      L v * traceChar v * (traceChar (-(y + v)) * ψ (y + v))
    rw [hc]
    ring
  simp_rw [hinner]
  rw [integral_mul_const, transform]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  show L v * traceChar v = traceChar (1 * v) * L v
  rw [one_mul, mul_comm]

/-- Integration by parts against the character. -/
theorem integral_traceChar_neg_mul_deriv
    (hder : ∀ y, HasLineDerivAt ℝ φ (φ' y) y 1) (hφi : Integrable φ measure)
    (hφ'i : Integrable φ' measure) :
    ∫ y, traceChar (-y) * φ' y ∂measure =
      4 * (Real.pi : ℂ) * I * ∫ y, traceChar (-y) * φ y ∂measure := by
  have hcont : Continuous fun y : ℂ => traceChar (-y) := continuous_traceChar.comp continuous_neg
  have hf : ∀ x : ℂ, HasLineDerivAt ℝ (fun y : ℂ => traceChar (-y))
      (-(4 * (Real.pi : ℂ) * I) * traceChar (-x)) x 1 := by
    intro x
    unfold HasLineDerivAt
    have h := hasDerivAt_traceChar_line (-1) x 0
    simp only [ofReal_zero, add_zero, neg_re, one_re, ofReal_neg, ofReal_one] at h
    convert h using 1
    · funext t
      simp only [Complex.real_smul, mul_one]
      congr 1
      ring
    · ring_nf
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := measure)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := fun y : ℂ => traceChar (-y))
    (f' := fun x => -(4 * (Real.pi : ℂ) * I) * traceChar (-x)) (g := φ) (g' := φ') (v := 1)
    (hφi.bdd_mul (c := ‖-(4 * (Real.pi : ℂ) * I)‖ * 1)
      (continuous_const.mul hcont).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_mul, norm_traceChar]))
    (hφ'i.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_traceChar _).le))
    (hφi.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_traceChar _).le))
    (fun x _ => hf x) (fun x _ => hder x)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h]
  simp_rw [mul_assoc (-(4 * (Real.pi : ℂ) * I))]
  rw [integral_const_mul]
  ring

/-- **The fiber identity.** For the kernel convolution `H y = ∫ K(v) φ(y + v) dv`, the integral of
`ē(y) H'(y)` equals `4πi γ ∫ ē(y) φ(y) dy`. -/
theorem integral_traceChar_neg_mul_kernel_conv_deriv (d : ℤ) {σ : ℂ} (hσ0 : 0 < σ.re)
    (hσ1 : σ.re < 1 / 2) (hφc : Continuous φ) (hφ'c : Continuous φ')
    (hder : ∀ y, HasLineDerivAt ℝ φ (φ' y) y 1) {C p : ℝ} (hp : 2 < p)
    (hφb : ∀ y, ‖φ y‖ ≤ C * (1 + ‖y‖) ^ (-p)) (hφ'b : ∀ y, ‖φ' y‖ ≤ C * (1 + ‖y‖) ^ (-p)) :
    Integrable (fun y => ∫ v, kernel d σ v * φ' (y + v) ∂measure) measure ∧
    ∫ y, traceChar (-y) * (∫ v, kernel d σ v * φ' (y + v) ∂measure) ∂measure =
      4 * (Real.pi : ℂ) * I * gammaFactor d σ * ∫ y, traceChar (-y) * φ y ∂measure := by
  have hφi := integrable_of_decay hφc hp hφb
  have hφ'i := integrable_of_decay hφ'c hp hφ'b
  have hφB := norm_le_of_decay (by linarith) hφb
  have hφ'B := norm_le_of_decay (by linarith) hφ'b
  have hsplit : ∀ y, ∫ v, kernel d σ v * φ' (y + v) ∂measure =
      ∫ v, near d σ v * φ' (y + v) ∂measure - ∫ v, farDeriv d σ v * φ (y + v) ∂measure := by
    intro y
    have hn : Integrable (fun v => near d σ v * φ' (y + v)) measure :=
      (integrable_near d hσ0).mul_bdd
        (hφ'c.comp (continuous_const.add continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun v => hφ'B _)
    have hf : Integrable (fun v => far d σ v * φ' (y + v)) measure :=
      (integrable_comp_add hφ'i y).bdd_mul (measurable_far d σ).aestronglyMeasurable
        (Eventually.of_forall (norm_far_le d (by linarith)))
    rw [sub_eq_add_neg, ← integral_far_mul_comp_add d hσ0 hσ1 hφc hder hφi hφ'i hφB y,
      ← integral_add hn hf]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [← near_add_far d σ v]
    ring
  have hA := (integrable_prod_mul_comp_add (integrable_near d hσ0) hφ'c hφ'i).integral_prod_left
  have hB := (integrable_prod_mul_comp_add (integrable_farDeriv d hσ0 hσ1) hφc
    hφi).integral_prod_left
  simp only at hA hB
  have hint : Integrable (fun y => ∫ v, kernel d σ v * φ' (y + v) ∂measure) measure :=
    (hA.sub hB).congr (Eventually.of_forall fun y => (hsplit y).symm)
  refine ⟨hint, ?_⟩
  have hcont : Continuous fun y : ℂ => traceChar (-y) := continuous_traceChar.comp continuous_neg
  have hA' := hA.bdd_mul (c := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_traceChar _).le)
  have hB' := hB.bdd_mul (c := 1) hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_traceChar _).le)
  simp_rw [hsplit, mul_sub]
  rw [integral_sub hA' hB',
    integral_traceChar_neg_mul_conv (integrable_near d hσ0) hφ'c hφ'i,
    integral_traceChar_neg_mul_conv (integrable_farDeriv d hσ0 hσ1) hφc hφi,
    integral_traceChar_neg_mul_deriv hder hφi hφ'i]
  have hT := transform_near_sub_transform_farDeriv d hσ0 hσ1
  have hc : (4 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← hT]
  field_simp

end Fiber

end Langlands.KazhdanPatterson.ComplexRegularizedTate
