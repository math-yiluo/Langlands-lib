import Langlands.Covering.KazhdanPatterson.KPRealRotationAmplitude
import Langlands.Covering.KazhdanPatterson.KPRealRotationContinuation
import Langlands.Covering.KazhdanPatterson.KPRealSimpleNormalization

/-! # The real double-cover local inverse on a rotation slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set MeasureTheory Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Real Topology

local notation "R" => KPRealRotationCircle
local notation "H" => Set.ofPred (fun u : ℂ => -(1 / 2 : ℝ) < Complex.re u)

private theorem integrableOn_angleIntegrand_of_one_lt {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] {A : ℝ → B} (hA : Continuous A) {u : ℂ}
    (hu : 1 < u.re) : IntegrableOn (angleIntegrand A u) (Ioo 0 π) := by
  have hw : ContinuousOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1)) (Icc 0 π) := by
    intro θ hθ
    have hs := (Complex.continuous_ofReal.comp Real.continuous_sin).continuousAt (x := θ)
    have hsin : 0 ≤ (Real.sin θ : ℂ).re := by
      simpa only [Complex.ofReal_re] using Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hu' : 0 < (u - 1).re := by simpa only [Complex.sub_re, Complex.one_re] using sub_pos.mpr hu
    exact (ContinuousAt.comp (f := fun θ : ℝ => (Real.sin θ : ℂ))
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hsin) hu') hs).continuousWithinAt
  exact ((hw.smul hA.continuousOn).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- Evaluating the normalized angle continuation gives the cleared scalar
angle integral on the half-plane `1 < Re(u)`. -/
theorem kpRealRotationNormalizedAngle_apply_spec (δ : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) {u : ℂ} (hu : 1 < u.re) (t : R) :
    gammaReal.denominator (1 + 2 * u) * kpRealRotationNormalizedAngle δ F u t =
      gammaReal.denominator (2 * u) *
        ∫ θ in Ioo 0 π, angleIntegrand (fun θ => F (((θ + δ : ℝ) : R) + t)) u θ := by
  let e : C(R, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
  let A (θ : ℝ) := kpRealRotationTranslate ((θ + δ : ℝ) : R) F
  have hA : Continuous A := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ℝ × R => F (((q.1 + δ : ℝ) : R) + q.2))
    exact F.continuous.comp (((AddCircle.continuous_mk' (4 * π)).comp
      (continuous_fst.add continuous_const)).add continuous_snd)
  have hint := integrableOn_angleIntegrand_of_one_lt hA hu
  have hs := congrArg e (kpRealRotationNormalizedAngle_spec δ hF (by linarith : 0 < u.re))
  rw [map_smul, map_smul] at hs
  change _ * kpRealRotationNormalizedAngle δ F u t = _ * e (∫ θ in Ioo 0 π, angleIntegrand A u θ)
    at hs
  rw [← e.integral_comp_comm hint] at hs
  simpa only [e, A, angleIntegrand, map_smul, ContinuousMap.evalCLM_apply,
    kpRealRotationTranslate_apply] using hs

variable {E : Type*} [Group E]

/-- A local normalization is holomorphic on the real double-cover half-plane
on the rotation slice through `g` and satisfies the cleared cotangent
integral equation for `1 < Re(u)`. -/
def IsKPRealRotationLocalNormalization (k x : ℝ → E) (δ : ℝ) (F M : ℂ → E → ℂ) (g : E) : Prop :=
  ∀ t : ℝ, DifferentiableOn ℂ (fun u => M u (k t * g)) H ∧
    ∀ u : ℂ, 1 < u.re →
      gammaReal.denominator (1 + 2 * u) * M u (k t * g) =
        gammaReal.denominator (2 * u) *
          ∫ y : ℝ, F u (k (π / 2 + δ) * x y * (k t * g))

/-- The cotangent chart and the covariance of the flat amplitude determine
the restriction of a local normalization to the rotation slice. -/
theorem IsKPRealRotationLocalNormalization.eq_angle {k x a : ℝ → E} {δ : ℝ}
    {F M : ℂ → E → ℂ} {g : E} (hM : IsKPRealRotationLocalNormalization k x δ F M g)
    (hk : ∀ s t, k (s + t) = k s * k t)
    (hchart : ∀ θ ∈ Ioo 0 π, k (π / 2 + δ) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + δ)))
    (hU : ∀ u t y, F u (x t * y) = F u y)
    (hA : ∀ u t y, F u (a t * y) = Complex.exp ((u + 1) * (t : ℂ)) * F u y)
    (hflat : ∀ u θ, F u (k θ * g) = F 0 (k θ * g))
    (hF : ContDiff ℝ 1 (fun t => F 0 (k t * g)))
    (hanti : Function.Antiperiodic (fun t => F 0 (k t * g)) (2 * π))
    (t : ℝ) :
    EqOn (fun u => M u (k t * g))
      (fun u => kpRealRotationNormalizedAngle δ (kpRealRotationAmplitude hF.continuous hanti) u
        (t : R)) H := by
  let B := kpRealRotationAmplitude hF.continuous hanti
  let e : C(R, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (t : R)
  have hB : ContDiff ℝ 1 (fun θ : ℝ => B (θ : R)) := by simpa only [B, kpRealRotationAmplitude_coe]
  have hhol := e.differentiable.comp_differentiableOn
    (differentiableOn_kpRealRotationNormalizedAngle δ hB)
  have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected H :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear _).isPreconnected
  have htwo : (2 : ℂ) ∈ H := by
    change -(1 / 2 : ℝ) < (2 : ℂ).re
    norm_num
  refine ((hM t).1.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hhol.analyticOnNhd hopen) hpre htwo ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {u : ℂ | (1 : ℝ) < u.re} by norm_num)] with u hu
  have hΓ : gammaReal.denominator (1 + 2 * u) ≠ 0 := by
    apply inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    linarith
  apply mul_left_cancel₀ hΓ
  have hcot := realRankOneIntegral_eq_angleIntegral (fun θ => k (θ + δ)) x a F (k t * g)
    hchart hU hA (fun v θ => by
      simpa only [hk, mul_assoc] using hflat v (θ + δ + t)) u
  have hs := kpRealRotationNormalizedAngle_apply_spec δ hB hu (t : R)
  rw [(hM t).2 u hu, hcot, hs]
  simp only [B, ← AddCircle.coe_add, kpRealRotationAmplitude_coe, hk, mul_assoc]

/-- Once the two local normalizations act by their opposite angle formulas
on a pair of smooth amplitudes, the outer value at the base point is twice
the initial value when the first normalization gives the second amplitude. -/
theorem kpRealRotationLocalNormalization_opposite
    {k : ℝ → E} (hk₀ : k 0 = 1) {δ : ℝ} {f g : E → ℂ} {y : E}
    (hf : ContDiff ℝ 1 (fun t => f (k t * y)))
    (hg : ContDiff ℝ 1 (fun t => g (k t * y)))
    (haf : Function.Antiperiodic (fun t => f (k t * y)) (2 * π))
    (hag : Function.Antiperiodic (fun t => g (k t * y)) (2 * π))
    {u : ℂ} (hl : -(1 / 2 : ℝ) < u.re) (hr : u.re < 1 / 2) {v : ℂ}
    (hM : ∀ t : ℝ, kpRealRotationNormalizedAngle δ (kpRealRotationAmplitude hf.continuous haf)
      u (t : R) = g (k t * y))
    (hN : kpRealRotationNormalizedAngle (-π - δ) (kpRealRotationAmplitude hg.continuous hag)
      (-u) (0 : R) = v) :
    v = 2 * f y := by
  let F := kpRealRotationAmplitude hf.continuous haf
  let G := kpRealRotationAmplitude hg.continuous hag
  have hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R)) := by simpa only [F, kpRealRotationAmplitude_coe]
  have hG : ContDiff ℝ 1 (fun t : ℝ => G (t : R)) := by simpa only [G, kpRealRotationAmplitude_coe]
  have heq : kpRealRotationNormalizedAngle δ F u = G := by
    ext t
    induction t using QuotientAddGroup.induction_on with
    | _ t =>
      simpa only [F, G, kpRealRotationAmplitude_coe] using hM t
  have hmid : ContDiff ℝ 1 (fun t : ℝ => kpRealRotationNormalizedAngle δ F u (t : R)) := by
    rw [heq]
    exact hG
  have hcomp := kpRealRotationNormalizedAngle_opposite δ hF
    (kpRealRotationTranslate_amplitude hf.continuous haf) hl hr hmid
  rw [heq] at hcomp
  have hv := congrArg (fun A : C(R, ℂ) => A ((0 : ℝ) : R)) hcomp
  change kpRealRotationNormalizedAngle (-π - δ) G (-u) 0 = 2 * F 0 at hv
  have hzero : F (0 : R) = f y := by
    rw [← AddCircle.coe_zero]
    change kpRealRotationAmplitude hf.continuous haf ((0 : ℝ) : R) = f y
    rw [kpRealRotationAmplitude_coe, hk₀, one_mul]
  rw [hN, hzero] at hv
  exact hv

end Langlands.KazhdanPatterson
