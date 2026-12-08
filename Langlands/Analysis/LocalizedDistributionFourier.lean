import Langlands.Analysis.CompactSchwartzTestMultiplier
import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Analysis.EllipticPlaneWaveDecay
import Langlands.Analysis.SchwartzScaledCutoff
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Fourier recovery of a localized smooth distribution -/

noncomputable section

open FourierTransform Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform InnerProductSpace SchwartzMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Opens E} {K : Compacts E}

/-- Multiply a Schwartz test by a fixed smooth cutoff and evaluate the
distribution on the resulting compact test. -/
def compactLocalizedDistribution (hK : (K : Set E) ⊆ Ω) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (χ : 𝓓_{K}(E, ℂ)) : 𝓢(E, ℂ) →L[ℂ] ℂ :=
  T.comp ((TestFunction.ofSupportedInCLM ℂ hK).comp (compactSchwartzTestMultiplier χ))

end Cutoff

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E} {K : Compacts E}

private def fourierCovector (ξ : E) : E →L[ℝ] ℝ :=
  (2 * Real.pi) • innerSL ℝ ξ

private theorem norm_fourierCovector (ξ : E) : ‖fourierCovector ξ‖ = 2 * Real.pi * ‖ξ‖ := by
  rw [fourierCovector, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]

/-- The inverse Fourier transform of the localized distribution on plane
waves, with the positive Fourier phase. -/
def compactFourierEvaluation (hK : (K : Set E) ⊆ Ω) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (χ : 𝓓_{K}(E, ℂ)) (ξ : E) : ℂ :=
  compactPlaneWaveEvaluation hK T χ (fourierCovector ξ)

theorem continuous_compactFourierEvaluation (hK : (K : Set E) ⊆ Ω) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (χ : 𝓓_{K}(E, ℂ)) : Continuous (compactFourierEvaluation hK T χ) := by
  have hcovector : Continuous (fourierCovector (E := E)) :=
    (innerSL ℝ (E := E)).continuous.const_smul (2 * Real.pi)
  exact (continuous_compactPlaneWaveEvaluation hK T χ).comp hcovector

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem compactLocalizedDistribution_fourierInv_of_hasCompactSupport
    (hK : (K : Set E) ⊆ Ω) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ))
    (g : 𝓢(E, ℂ)) (hg : HasCompactSupport (g : E → ℂ)) :
    compactLocalizedDistribution hK T χ (𝓕⁻ g) =
      ∫ ξ, g ξ * compactFourierEvaluation hK T χ ξ := by
  let Φ (ξ x : E) := g ξ * (planeWave (fourierCovector ξ) x * χ x)
  let φ (ξ : E) := g ξ •
    TestFunction.ofSupportedIn hK (fixedSupportPlaneWaveTest (fourierCovector ξ) χ)
  let ψ := TestFunction.ofSupportedIn hK (compactSchwartzTestMultiplier χ (𝓕⁻ g))
  have hw : ContDiff ℝ ∞ (fun q : E × E ↦ planeWave (fourierCovector q.1) q.2) := by
    simp only [planeWave, fourierCovector, smul_apply, smul_eq_mul, innerSL_apply_apply]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_inner))).cexp
  have hΦ : ContDiff ℝ ∞ (fun q : E × E ↦ Φ q.1 q.2) :=
    ((g.smooth ⊤).comp contDiff_fst).mul (hw.mul (χ.contDiff.comp contDiff_snd))
  have hFam : SmoothCompactFamily Φ :=
    ⟨fun ξ ↦ hΦ.comp (contDiff_const.prodMk contDiff_id),
      fun n ↦ continuous_iteratedFDeriv_snd hΦ n,
      ⟨tsupport (g : E → ℂ), hg,
        fun ξ hξ x ↦ by simp [Φ, image_eq_zero_of_notMem_tsupport hξ]⟩⟩
  have hΦK (ξ x : E) (hx : x ∉ K) : Φ ξ x = 0 := by
    simp [Φ, χ.zero_on_compl hx]
  have hψ (x : E) : ψ x = ∫ ξ, Φ ξ x := by
    change compactSchwartzTestMultiplier χ (𝓕⁻ g) x = _
    rw [compactSchwartzTestMultiplier_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [Φ, planeWave, fourierCovector, smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [mul_comm Complex.I]
    ring
  have h := map_integral_family (μ := (volume : Measure E)) T hFam hK hΦK φ
    (fun ξ x ↦ rfl) ψ hψ
  change T ψ = _
  rw [h]
  simp only [φ, map_smul, smul_eq_mul, compactFourierEvaluation, compactPlaneWaveEvaluation]

private theorem integrable_norm_pow_mul_of_rapidDecay {F : E → ℂ} (hF : Continuous F)
    (hdecay : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E, 1 ≤ ‖ξ‖ → ‖ξ‖ ^ l * ‖F ξ‖ ≤ C)
    (k : ℕ) : Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖F ξ‖) := by
  let n := finrank ℝ E + 1
  obtain ⟨C, hC, hlarge⟩ := hdecay (k + n)
  obtain ⟨B, hsmall⟩ :=
    (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hF.continuousOn
  let A : ℝ := (2 : ℝ) ^ n * max C B
  have hmax : 0 ≤ max C B := hC.trans (le_max_left _ _)
  have hbound (ξ : E) : (1 + ‖ξ‖) ^ n * (‖ξ‖ ^ k * ‖F ξ‖) ≤ A := by
    by_cases hξ : ‖ξ‖ ≤ 1
    · have hξB : ξ ∈ Metric.closedBall (0 : E) 1 := by simpa [Metric.mem_closedBall] using hξ
      calc
        _ ≤ (2 : ℝ) ^ n * (1 * max C B) := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ (by positivity) (by linarith) _
          · exact mul_le_mul (pow_le_one₀ (norm_nonneg _) hξ)
              ((hsmall ξ hξB).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one
          · positivity
          · positivity
        _ = A := by simp [A]
    · have hξ' : 1 ≤ ‖ξ‖ := (lt_of_not_ge hξ).le
      calc
        _ ≤ (2 * ‖ξ‖) ^ n * (‖ξ‖ ^ k * ‖F ξ‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
        _ = (2 : ℝ) ^ n * (‖ξ‖ ^ (k + n) * ‖F ξ‖) := by rw [mul_pow, pow_add]; ring
        _ ≤ A := mul_le_mul_of_nonneg_left ((hlarge ξ hξ').trans (le_max_left _ _)) (by positivity)
  have hdim : (finrank ℝ E : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_succ_self (finrank ℝ E)
  have hint := (integrable_one_add_norm (E := E) (μ := volume) hdim).const_mul A
  refine hint.mono' ((continuous_norm.pow k).mul hF.norm).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (by positivity) n)).2 (by simpa only [mul_comm] using hbound ξ)

/-- Rapid decay of the localized plane-wave evaluation gives a smooth density
for the localized distribution. -/
theorem exists_smooth_density_compactLocalizedDistribution (hK : (K : Set E) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(E, ℂ))
    (hdecay : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E →L[ℝ] ℝ, 1 ≤ ‖ξ‖ →
      ‖ξ‖ ^ l * ‖compactPlaneWaveEvaluation hK T χ ξ‖ ≤ C) :
    ∃ v : E → ℂ, ContDiff ℝ ∞ v ∧ ∀ g : 𝓢(E, ℂ),
      compactLocalizedDistribution hK T χ g = ∫ x, g x * v x := by
  let F := compactFourierEvaluation hK T χ
  have hF : Continuous F := continuous_compactFourierEvaluation hK T χ
  have hmom (k : ℕ) : Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖F ξ‖) := by
    refine integrable_norm_pow_mul_of_rapidDecay hF (fun l ↦ ?_) k
    obtain ⟨C, hC, h⟩ := hdecay l
    refine ⟨C, hC, fun ξ hξ ↦ ?_⟩
    have hle : ‖ξ‖ ≤ ‖fourierCovector ξ‖ := by
      rw [norm_fourierCovector]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.one_le_pi_div_two])
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle _) (norm_nonneg _)).trans
      (h _ (hξ.trans hle))
  have hInt : Integrable F := (integrable_norm_iff hF.aestronglyMeasurable).mp (by simpa using hmom 0)
  have hLp : MemLp F 1 (volume : Measure E) := memLp_one_iff_integrable.mpr hInt
  let Q : 𝓢'(E, ℂ) := (hLp.toLp F : Lp ℂ 1 (volume : Measure E))
  have hQ (g : 𝓢(E, ℂ)) : Q g = ∫ x, g x * F x := by
    change (hLp.toLp F : 𝓢'(E, ℂ)) g = _
    rw [Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with x hx
    simp [hx, smul_eq_mul]
  let L := compactLocalizedDistribution hK T χ
  have hFourier (g : 𝓢(E, ℂ)) : L (𝓕⁻ g) = Q g := by
    have heq : (fun g : 𝓢(E, ℂ) ↦ L (𝓕⁻ g)) = fun g ↦ Q g :=
      Continuous.ext_on (dense_hasCompactSupport_schwartz (E := E))
        (L.continuous.comp continuous_fourierInv) Q.continuous
        (fun g hg ↦ (compactLocalizedDistribution_fourierInv_of_hasCompactSupport hK T χ g hg).trans
          (hQ g).symm)
    exact congrFun heq g
  refine ⟨𝓕 F, Real.contDiff_fourier (fun k _ ↦ hmom k), fun g ↦ ?_⟩
  have h := hFourier (𝓕 g)
  rw [fourierInv_fourier_eq, hQ, SchwartzMap.fourier_coe] at h
  refine h.trans ?_
  simpa only [Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul, LinearMap.flip_apply,
    innerₗ_apply_apply, real_inner_comm] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner
      g.integrable hInt)

end Fourier

end Langlands.Analysis
