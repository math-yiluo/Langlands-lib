import Langlands.Representation.NormalizedIntertwining.Archimedean.RealGammaRegularizedCrossings
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairAnalytic
import Langlands.Representation.Archimedean.RealExponentDeformation

/-! Entire scalar numerators at the closed-cone center of the normalized size-two exchange. -/

noncomputable section

open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealBlockMultiplierAnalytic RealInducedPairGammaMap
open RealExponentDeformation (evalAt)
open RealInducedSwapGeneric RealInducedSwapInverse Filter

/-- Iterated division by the coordinate at a removable zero, with the divided-slope values
at zero. -/
def divideAtZero (n : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (fun h => dslope h 0)^[n] f

theorem divideAtZero_differentiable (n : ℕ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) : Differentiable ℂ (divideAtZero n f) := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
      rw [divideAtZero, Function.iterate_succ_apply, ← divideAtZero]
      apply ih
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn

/-- A continuous local quotient by a power at zero gives the value at zero and the global
factorization of the iterated entire divided slope. -/
theorem divideAtZero_spec (n : ℕ) {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hh : ContinuousAt h 0) (heq : f =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => z ^ n * h z)) :
    divideAtZero n f 0 = h 0 ∧ ∀ z, f z = z ^ n * divideAtZero n f z := by
  induction n generalizing f with
  | zero =>
      have heq' : f =ᶠ[𝓝[≠] (0 : ℂ)] h := by simpa using heq
      exact ⟨tendsto_nhds_unique_of_eventuallyEq
        (hf.continuous.continuousAt.continuousWithinAt) hh.continuousWithinAt heq',
        fun z => by simp [divideAtZero]⟩
  | succ n ih =>
      have hg : ContinuousAt (fun z : ℂ => z ^ (n + 1) * h z) 0 := (continuousAt_id.pow _).mul hh
      have hf₀ : f 0 = 0 := by
        simpa using tendsto_nhds_unique_of_eventuallyEq
          (hf.continuous.continuousAt.continuousWithinAt) hg.continuousWithinAt heq
      have hdf : Differentiable ℂ (dslope f 0) := by
        rw [← differentiableOn_univ]
        exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
      have hds : ∀ z : ℂ, z * dslope f 0 z = f z := fun z => by
        simpa using sub_smul_dslope_of_zero hf₀ z
      have heq' : dslope f 0 =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => z ^ n * h z) := by
        filter_upwards [heq, self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with z hz hz₀
        apply mul_left_cancel₀ (show z ≠ 0 from hz₀)
        rw [hds, hz, pow_succ']
        ring
      obtain ⟨hvalue, hdivide⟩ := ih hdf heq'
      rw [divideAtZero, Function.iterate_succ_apply, ← divideAtZero]
      refine ⟨hvalue, fun z => ?_⟩
      rw [← hds z, hdivide z, pow_succ']
      ring

/-- The reciprocal Gamma denominator for the normalized four-character formula, divided by
its vanishing power at the center. -/
def realInducedPairReducedDenominator (d e : ComplexCharacterData) : ℂ → ℂ :=
  divideAtZero (realInducedPairCharacterPoleOrder d e) (realInducedPairReciprocalGamma d e 0)

/-- The corresponding entire scalar numerator after division by the same power. -/
def realInducedPairReducedNumerator (d e : ComplexCharacterData) (f : KF 4 (source d e))
    (g : Langlands.GeneralLinear 4 ℝ) : ℂ → ℂ :=
  divideAtZero (realInducedPairCharacterPoleOrder d e)
    (fun z => realInducedPairCoarseGammaRatio d e z * evalAt (expanded e d) g (entireMap d e z f))

theorem realInducedPairReducedDenominator_differentiable (d e : ComplexCharacterData) :
    Differentiable ℂ (realInducedPairReducedDenominator d e) := by
  apply divideAtZero_differentiable
  unfold realInducedPairReciprocalGamma
  exact Differentiable.fun_finsetProd fun i _ => gammaReal.entire.comp (differentiable_id.const_add _)

/-- The denominator has the prescribed global factorization and is regular at the center. -/
theorem realInducedPairReducedDenominator_spec {d e : ComplexCharacterData}
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re) :
    realInducedPairReducedDenominator d e 0 ≠ 0 ∧ ∀ z,
      realInducedPairReciprocalGamma d e 0 z =
        z ^ realInducedPairCharacterPoleOrder d e * realInducedPairReducedDenominator d e z := by
  obtain ⟨Q, hQ, hQ₀, hfactor⟩ := realInducedPair_unshiftedGamma_factor hp hq hz
  have hd : Differentiable ℂ (realInducedPairReciprocalGamma d e 0) := by
    unfold realInducedPairReciprocalGamma
    exact Differentiable.fun_finsetProd fun i _ => gammaReal.entire.comp (differentiable_id.const_add _)
  obtain ⟨hval, h⟩ := divideAtZero_spec _ hd hQ.continuousAt (Eventually.of_forall hfactor)
  refine ⟨?_, h⟩
  unfold realInducedPairReducedDenominator
  rwa [hval]

private theorem coarse_ratio_differentiable (d e : ComplexCharacterData) :
    Differentiable ℂ (realInducedPairCoarseGammaRatio d e) := by
  unfold realInducedPairCoarseGammaRatio
  change Differentiable ℂ (fun z : ℂ =>
    ((z + (d.exponent - e.exponent) + ((d.weight - e.weight).natAbs : ℂ) / 2) /
      (2 * (Real.pi : ℂ))) *
    ((z + (d.exponent - e.exponent) + ((d.weight + e.weight).natAbs : ℂ) / 2) /
      (2 * (Real.pi : ℂ))))
  fun_prop

theorem realInducedPairReducedNumerator_differentiable (d e : ComplexCharacterData)
    (f : KF 4 (source d e)) (g : Langlands.GeneralLinear 4 ℝ) :
    Differentiable ℂ (realInducedPairReducedNumerator d e f g) :=
  divideAtZero_differentiable _ ((coarse_ratio_differentiable d e).mul
    (fun z => (entireMap_analytic d e z f (evalAt (expanded e d) g)).differentiableAt))

/-- Division removes the common power from each scalar numerator and gives the
continued four-crossing coefficient times the reduced denominator at the center. -/
theorem realInducedPairReducedNumerator_spec_of_continuation {d e : ComplexCharacterData}
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re)
    {T : ℂ → KF 4 (source d e) →ₗ[ℂ] KF 4 (expanded e d)}
    (hT : ∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0)
    (hT_eq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ hg : IsGenericShift d e z,
      T z = (realInducedPairCoarseGammaRatio d e z * realInducedPairReciprocalGamma d e 1 z /
        realInducedPairReciprocalGamma d e 0 z) •
        RealInducedSwapShifted.rawMap d e (genericFourCrossings hg))
    (f : KF 4 (source d e)) (g : Langlands.GeneralLinear 4 ℝ) :
    realInducedPairReducedNumerator d e f g 0 =
      realInducedPairReducedDenominator d e 0 * evalAt (expanded e d) g (T 0 f) ∧
    ∀ z, realInducedPairCoarseGammaRatio d e z * evalAt (expanded e d) g (entireMap d e z f) =
      z ^ realInducedPairCharacterPoleOrder d e * realInducedPairReducedNumerator d e f g z := by
  obtain ⟨hD₀, hD⟩ := realInducedPairReducedDenominator_spec hp hq hz
  let E := evalAt (expanded e d) g
  let D := realInducedPairReducedDenominator d e
  let H (w : ℂ) := D w * E (T w f)
  have hH : ContinuousAt H 0 :=
    ((realInducedPairReducedDenominator_differentiable d e).continuous.continuousAt).mul
      (hT f E).continuousAt
  have hDn : ∀ᶠ w in 𝓝[≠] (0 : ℂ), D w ≠ 0 :=
    (((realInducedPairReducedDenominator_differentiable d e).continuous.continuousAt).eventually_ne
      hD₀).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 := self_mem_nhdsWithin
  have hloc : (fun w => realInducedPairCoarseGammaRatio d e w * E (entireMap d e w f))
      =ᶠ[𝓝[≠] (0 : ℂ)] (fun w => w ^ realInducedPairCharacterPoleOrder d e * H w) := by
    filter_upwards [hT_eq, hDn, hne] with w htw hwD hw
    obtain ⟨hg, htw⟩ := htw
    simp only [H, LinearMap.smul_apply, map_smul, smul_eq_mul, htw, entireMap_eq_generic d e hg]
    rw [hD w]
    dsimp only [D] at hwD ⊢
    field_simp [hwD, pow_ne_zero _ hw]
  exact divideAtZero_spec _ ((coarse_ratio_differentiable d e).mul
    fun w => (entireMap_analytic d e w f E).differentiableAt) hH hloc

/-- The same power can be removed from every scalar coefficient of the entire normalized
numerator. -/
theorem realInducedPairReducedNumerator_spec {d e : ComplexCharacterData}
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re)
    (f : KF 4 (source d e)) (g : Langlands.GeneralLinear 4 ℝ) (z : ℂ) :
    realInducedPairCoarseGammaRatio d e z * evalAt (expanded e d) g (entireMap d e z f) =
      z ^ realInducedPairCharacterPoleOrder d e * realInducedPairReducedNumerator d e f g z := by
  obtain ⟨T, hT, _, hT_eq⟩ := real_inducedPair_normalized_fourCrossings_analytic d e hp hq hz
  exact (realInducedPairReducedNumerator_spec_of_continuation hp hq hz hT hT_eq f g).2 z

end Langlands.NormalizedIntertwining.Archimedean
