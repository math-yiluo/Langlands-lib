import Langlands.Analysis.LocalizedDistributionFourier
import Langlands.Analysis.SmoothChartTestPullback
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # Point masses from localized plane-wave pairings -/

open FourierTransform Function MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform SchwartzMap

namespace Langlands.Analysis

noncomputable section

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull back compact tests along a continuous real linear equivalence. -/
def linearEquivalenceTestPullback (e : A ≃L[ℝ] E) :
    𝓓((⊤ : Opens E), ℂ) →L[ℂ] 𝓓((⊤ : Opens A), ℂ) :=
  smoothChartTestPullback e.toHomeomorph.toOpenPartialHomeomorph
    e.toContinuousLinearMap.contDiff.contDiffOn

@[simp]
theorem linearEquivalenceTestPullback_apply (e : A ≃L[ℝ] E)
    (F : 𝓓((⊤ : Opens E), ℂ)) (x : A) :
    linearEquivalenceTestPullback e F x = F (e x) :=
  smoothChartTestPullback_apply _ _ _ (mem_univ x)

open private compactLocalizedDistribution_fourierInv_of_hasCompactSupport from
  Langlands.Analysis.LocalizedDistributionFourier

private theorem compactLocalizedDistribution_eq_pointMass_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {K : Compacts V} {Ω : Opens V} (hK : (K : Set V) ⊆ Ω)
    (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(V, ℂ)) (c : ℂ)
    (hc : ∀ ξ : V →L[ℝ] ℝ, compactPlaneWaveEvaluation hK T χ ξ = c)
    (f : 𝓢(V, ℂ)) :
    compactLocalizedDistribution hK T χ f = f 0 * c := by
  let L := compactLocalizedDistribution hK T χ
  have hcompact (g : 𝓢(V, ℂ)) (hg : HasCompactSupport (g : V → ℂ)) :
      L (𝓕⁻ g) = (𝓕⁻ g) 0 * c := by
    change compactLocalizedDistribution hK T χ (𝓕⁻ g) = _
    rw [compactLocalizedDistribution_fourierInv_of_hasCompactSupport hK T χ g hg]
    simp only [compactFourierEvaluation, hc, integral_mul_const, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq', inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_smul]
  let ev : 𝓢(V, ℂ) →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ (0 : V)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
  have heq : (fun g : 𝓢(V, ℂ) => L (𝓕⁻ g)) = fun g => (𝓕⁻ g) 0 * c :=
    Continuous.ext_on (dense_hasCompactSupport_schwartz (E := V))
      (L.continuous.comp continuous_fourierInv)
      ((ev.continuous.comp continuous_fourierInv).mul continuous_const) hcompact
  simpa only [fourierInv_fourier_eq] using congrFun heq (𝓕 f)

variable [FiniteDimensional ℝ A]

/-- A compact localization with constant plane-wave pairing acts as a point mass
    at zero. Fourier inversion is applied in Euclidean coordinates. -/
theorem compactLocalizedDistribution_eq_apply_zero_of_planeWave
    {K : Compacts A} (T : 𝓓((⊤ : Opens A), ℂ) →L[ℂ] ℂ) (χ : 𝓓_{K}(A, ℂ)) (c : ℂ)
    (hc : ∀ ξ : A →L[ℝ] ℝ, compactPlaneWaveEvaluation (subset_univ _) T χ ξ = c)
    (f : 𝓢(A, ℂ)) :
    compactLocalizedDistribution (subset_univ _) T χ f = f 0 * c := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ A))
  let e : A ≃L[ℝ] V := toEuclidean
  let K' : Compacts V := ⟨e '' (K : Set A), K.isCompact.image e.continuous⟩
  let χ' : 𝓓_{K'}(V, ℂ) := ContDiffMapSupportedIn.of_support_subset
    (χ.contDiff.comp e.symm.toContinuousLinearMap.contDiff) (fun y hy =>
      ⟨e.symm y, χ.support_subset hy, e.apply_symm_apply y⟩)
  have hχ (x : A) : χ' (e x) = χ x := by
    change χ (e.symm (e x)) = χ x
    rw [e.symm_apply_apply]
  let T' : 𝓓((⊤ : Opens V), ℂ) →L[ℂ] ℂ := T.comp (linearEquivalenceTestPullback e)
  have hwave (ξ : V →L[ℝ] ℝ) :
      compactPlaneWaveEvaluation (subset_univ _) T' χ' ξ = c := by
    change T (linearEquivalenceTestPullback e
      (TestFunction.ofSupportedIn (subset_univ _) (fixedSupportPlaneWaveTest ξ χ'))) = c
    rw [show linearEquivalenceTestPullback e
        (TestFunction.ofSupportedIn (subset_univ _) (fixedSupportPlaneWaveTest ξ χ')) =
          TestFunction.ofSupportedIn (subset_univ _)
            (fixedSupportPlaneWaveTest (ξ.comp e.toContinuousLinearMap) χ) from by
      ext x
      simp [planeWave, hχ]]
    exact hc _
  let f' := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f
  have hf (x : A) : f' (e x) = f x := by
    change f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  have hmain := compactLocalizedDistribution_eq_pointMass_inner (subset_univ _) T' χ' c hwave f'
  change T (linearEquivalenceTestPullback e
    (TestFunction.ofSupportedIn (subset_univ _) (compactSchwartzTestMultiplier χ' f'))) =
      f' 0 * c at hmain
  rw [show linearEquivalenceTestPullback e
      (TestFunction.ofSupportedIn (subset_univ _) (compactSchwartzTestMultiplier χ' f')) =
        TestFunction.ofSupportedIn (subset_univ _) (compactSchwartzTestMultiplier χ f) from by
    ext x
    simp [compactSchwartzTestMultiplier_apply, hχ, hf]] at hmain
  have h0 : f' 0 = f 0 := by simpa only [map_zero] using hf 0
  rw [h0] at hmain
  exact hmain

end

end Langlands.Analysis
