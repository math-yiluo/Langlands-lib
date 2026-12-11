import Langlands.Covering.GenuineEnvelopingRightTranslation
import Langlands.Covering.KazhdanPatterson.KPArchimedeanMellin
import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Representation.Archimedean.RealStandardModuleFourier
import Langlands.Representation.Archimedean.RealSwapLandingRankOne

/-! # The real rank-one angle integral on a cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.LocalFactor.Archimedean
open RealSwapLandingRankOne
open NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Classical ContDiff Manifold Matrix.Norms.Operator Topology

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E]
  [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* AdelicGL K r}

/-- Evaluating an archimedean-smooth function along a lifted one-place rotation is smooth. -/
theorem contDiff_coveredRealRotationAmplitude (P : ArchimedeanPlaceModel K ℝ) (i : ℕ)
    {k : ℝ → E} (hk : Continuous k) (hk₀ : k 0 = 1)
    (hkadd : ∀ s t, k (s + t) = k s * k t)
    (hkproj : ∀ t, p (k t) = P.inclusion r (blockRotation r i t))
    {f : E → ℂ} (hf : IsArchimedeanSmooth p f) (g : E) :
    ContDiff ℝ ∞ (fun t => f (k t * g)) := by
  rw [← contMDiff_iff_contDiff]
  intro θ
  obtain ⟨H, hH⟩ := (hf.comp_mul_right g) (k θ)
  let R : ℝ → ArchimedeanGL K r :=
    fun t => P.mixedInclusion r (blockRotation r i (t - θ))
  have hR : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ArchimedeanMatrix K r) ∞ R :=
    P.contMDiff_mixedInclusion.comp ((contMDiff_blockRotation r i).comp
      (contMDiff_id.sub contMDiff_const))
  have hmodel : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t => H.val ((archimedeanGLCoordinates K r).symm (R t))) :=
    H.property.comp hR
  have hcont : Continuous (fun t : ℝ => k (t - θ)) :=
    hk.comp (continuous_id.sub continuous_const)
  have htend : Tendsto (fun t : ℝ => k (t - θ)) (𝓝 θ) (𝓝 (1 : E)) := by
    simpa only [sub_self, hk₀] using hcont.tendsto θ
  apply hmodel.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [htend.eventually hH] with t ht
  rw [show k t = k θ * k (t - θ) by rw [← hkadd, show θ + (t - θ) = t by ring]]
  exact ht _ (hkproj (t - θ))

omit [Field K] [NumberField K] [TopologicalSpace E] [IsTopologicalGroup E] in
/-- The cotangent substitution changes the torus weight of exponent `u+1` into the angle
weight of exponent `u-1`. The upper transvection acts trivially on the left. -/
theorem realRankOneIntegral_eq_angleIntegral (k x a : ℝ → E) (F : ℂ → E → ℂ) (g : E)
    (hchart : ∀ θ ∈ Ioo 0 Real.pi, k (Real.pi / 2) * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ))
    (hU : ∀ u t y, F u (x t * y) = F u y)
    (hA : ∀ u t y, F u (a t * y) = Complex.exp ((u + 1) * (t : ℂ)) * F u y)
    (hflat : ∀ u θ, F u (k θ * g) = F 0 (k θ * g)) (u : ℂ) :
    (∫ y : ℝ, F u (k (Real.pi / 2) * x y * g)) =
      ∫ θ in Ioo 0 Real.pi, angleIntegrand (fun t => F 0 (k t * g)) u θ := by
  rw [integral_eq_integral_cotan]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hp := sin_pos_of_mem_Ioo hθ
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [hchart θ hθ, mul_assoc (x _), hU, mul_assoc (a _), hA, hflat]
  have hpow : Complex.exp ((u + 1) * (Real.log (Real.sin θ) : ℂ)) =
      (Real.sin θ : ℂ) ^ (u + 1) := by
    rw [Complex.cpow_def_of_ne_zero hs, Complex.ofReal_log hp.le, mul_comm]
  rw [hpow, angleIntegrand, Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  rw [← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hs]
  congr 1
  push_cast
  ring

private theorem den_gammaReal_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    gammaReal.denominator z ≠ 0 := by
  intro hp
  obtain ⟨m, hm⟩ := (gammaReal_isPole z).mp hp
  rw [hm, Complex.neg_re, Complex.mul_re] at hz
  norm_num at hz
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  linarith

/-- A flat real rank-one coefficient in lifted angle coordinates has a holomorphic normalized
integral on the root strip. Odd parity requires cancellation of the two limiting amplitudes. -/
def KPRealSimpleNormalizationStatement
    {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {p : E →* AdelicGL K r} : Prop :=
  ∀ (P : ArchimedeanPlaceModel K ℝ) (i : ℕ) (n : ℕ), 0 < n →
    ∀ (parity : Fin 2) (k x a : ℝ → E) (F : ℂ → E → ℂ) (g : E),
      Continuous k → k 0 = 1 → (∀ s t, k (s + t) = k s * k t) →
      (∀ t, p (k t) = P.inclusion r (blockRotation r i t)) →
      IsArchimedeanSmooth p (F 0) →
      (∀ θ ∈ Ioo 0 Real.pi, k (Real.pi / 2) * x (cotan θ) =
        x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
      (∀ u t y, F u (x t * y) = F u y) →
      (∀ u t y, F u (a t * y) = Complex.exp ((u + 1) * (t : ℂ)) * F u y) →
      (∀ u θ, F u (k θ * g) = F 0 (k θ * g)) →
      (parity ≠ 0 → F 0 g + F 0 (k Real.pi * g) = 0) →
      ∃ N : ℂ → ℂ, DifferentiableOn ℂ N {u | -1 < (n : ℝ) * u.re} ∧
        ∀ u, 0 < u.re →
          gammaReal.denominator (1 + n * u + parity.val) * N u =
            gammaReal.denominator (n * u + parity.val) *
              ∫ y : ℝ, F u (k (Real.pi / 2) * x y * g)

/-- The normalized simple integral, with its zero-parameter value in even parity. -/
def KPRealSimpleNormalizationWithDivisorStatement
    {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type w} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {p : E →* AdelicGL K r} : Prop :=
  ∀ (P : ArchimedeanPlaceModel K ℝ) (i : ℕ) (n : ℕ), 0 < n →
    ∀ (parity : Fin 2) (k x a : ℝ → E) (F : ℂ → E → ℂ) (g : E),
      Continuous k → k 0 = 1 → (∀ s t, k (s + t) = k s * k t) →
      (∀ t, p (k t) = P.inclusion r (blockRotation r i t)) →
      IsArchimedeanSmooth p (F 0) →
      (∀ θ ∈ Ioo 0 Real.pi, k (Real.pi / 2) * x (cotan θ) =
        x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
      (∀ u t y, F u (x t * y) = F u y) →
      (∀ u t y, F u (a t * y) = Complex.exp ((u + 1) * (t : ℂ)) * F u y) →
      (∀ u θ, F u (k θ * g) = F 0 (k θ * g)) →
      (parity ≠ 0 → F 0 g + F 0 (k Real.pi * g) = 0) →
      ∃ N : ℂ → ℂ, DifferentiableOn ℂ N {u | -1 < (n : ℝ) * u.re} ∧
        (∀ u, 0 < u.re →
          gammaReal.denominator (1 + n * u + parity.val) * N u =
            gammaReal.denominator (n * u + parity.val) *
              ∫ y : ℝ, F u (k (Real.pi / 2) * x y * g)) ∧
        (parity = 0 → N 0 = (n : ℂ) / 2 * (F 0 g + F 0 (k Real.pi * g)))

theorem kpRealSimpleNormalizationWithDivisor :
    KPRealSimpleNormalizationWithDivisorStatement (p := p) := by
  intro P i n hn parity k x a F g hk hk₀ hkadd hkproj hF hchart hU hA hflat hparity
  let B : ℝ → ℂ := fun θ => F 0 (k θ * g)
  have hB : ContDiff ℝ 1 B :=
    (contDiff_coveredRealRotationAmplitude P i hk hk₀ hkadd hkproj hF g).of_le (by simp)
  have hBodd (hp : parity ≠ 0) : B 0 + B Real.pi = 0 := by
    simpa only [B, hk₀, one_mul] using hparity hp
  obtain ⟨R, hR, hRval, hR0⟩ := kpRealAngleMellinContinuation_with_value n parity B hB hBodd
  let D : ℂ → ℂ := fun u => gammaReal.denominator (1 + n * u + parity.val)
  have hD : Differentiable ℂ D :=
    gammaReal.entire.comp
      ((((differentiable_id.const_mul (n : ℂ)).const_add 1).add_const (parity.val : ℂ)))
  have hDne (u : ℂ) (hu : -1 < (n : ℝ) * u.re) : D u ≠ 0 := by
    apply den_gammaReal_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    have hp : (0 : ℝ) ≤ parity.val := Nat.cast_nonneg _
    linarith
  have hsub : {u : ℂ | -1 < (n : ℝ) * u.re} ⊆ {u : ℂ | -1 < u.re} := by
    intro u hu
    change -1 < (n : ℝ) * u.re at hu
    change -1 < u.re
    by_contra! h
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hle := mul_le_mul_of_nonneg_left h (zero_le_one.trans hn')
    linarith
  refine ⟨fun u => R u / D u, (hR.mono hsub).div hD.differentiableOn hDne, ?_, ?_⟩
  · intro u hu
    have hu' : -1 < (n : ℝ) * u.re :=
      neg_one_lt_zero.trans (mul_pos (by exact_mod_cast hn) hu)
    change D u * (R u / D u) = _
    rw [mul_div_cancel₀ _ (hDne u hu'), hRval u hu,
      realRankOneIntegral_eq_angleIntegral k x a F g hchart hU hA hflat]
  · intro hp0
    have hΓ : gammaReal.denominator 1 = 1 := by
      change (Complex.Gammaℝ 1)⁻¹ = _
      simp [Complex.Gammaℝ_one]
    have hD0 : D 0 = 1 := by simpa [D, hp0] using hΓ
    change R 0 / D 0 = _
    rw [hD0, div_one, hR0 hp0]
    simp [B, hk₀]

theorem kpRealSimpleNormalization : KPRealSimpleNormalizationStatement (p := p) := by
  intro P i n hn parity k x a F g hk hk₀ hkadd hkproj hF hchart hU hA hflat hparity
  obtain ⟨N, hN, hval, _⟩ := kpRealSimpleNormalizationWithDivisor P i n hn parity k x a F g
    hk hk₀ hkadd hkproj hF hchart hU hA hflat hparity
  exact ⟨N, hN, hval⟩

end Langlands.KazhdanPatterson
