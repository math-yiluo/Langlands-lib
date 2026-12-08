import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairGammaDivisors
import Langlands.Representation.Archimedean.RealRegularizedCrossingSymbols

/-! Removal of the poles of the normalized four-character formula for a real block swap. -/

noncomputable section

open scoped Classical Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair RealBlockMultiplierAnalytic
open RealInducedSwapRegularizedFamily RealInducedSwapRegularization RealInducedSwapInverse
open RealFiniteLayerRegularization
open Filter

private def coarseArgument₁ (d e : ComplexCharacterData) (z : ℂ) : ℂ :=
  z + (d.exponent - e.exponent) + ((d.weight - e.weight).natAbs : ℂ) / 2

private def coarseArgument₂ (d e : ComplexCharacterData) (z : ℂ) : ℂ :=
  z + (d.exponent - e.exponent) + ((d.weight + e.weight).natAbs : ℂ) / 2

/-- The ratio of the two reciprocal complex Gamma products at the original and
unit-shifted arguments, expressed as a polynomial. -/
def realInducedPairCoarseGammaRatio (d e : ComplexCharacterData) (z : ℂ) : ℂ :=
  (coarseArgument₁ d e z / (2 * (Real.pi : ℂ))) * (coarseArgument₂ d e z / (2 * (Real.pi : ℂ)))

private theorem pairL_denominator (d e : ComplexCharacterData) (z : ℂ) :
    (realPairLFactor [.induced d] [realParameterSystem.dual (.induced e)]).denominator z =
      gammaComplex.denominator (coarseArgument₁ d e z) *
        gammaComplex.denominator (coarseArgument₂ d e z) := by
  simp [realParameterSystem, Langlands.Global.RankinSelbergGlobal.RealLocalJacquet.dualBlock,
    realPairLFactor, realPairBlocks, RealBlock.tensor, denominator_realLFactor, RealBlock.lFactor,
    ComplexCharacterData.realInducedLFactor, ComplexCharacterData.lFactor, complexTateL,
    ComplexCharacterData.mul, ComplexCharacterData.inverse, ComplexCharacterData.conj,
    ReciprocalEntire.shift, coarseArgument₁, coarseArgument₂, sub_eq_add_neg, add_assoc]

/-- The polynomial gives the original reciprocal denominator times the inverse of
the shifted one wherever that ratio can be evaluated. -/
theorem realInducedPairCoarseGammaRatio_mul_shift (d e : ComplexCharacterData) (z : ℂ) :
    realInducedPairCoarseGammaRatio d e z *
        (realPairLFactor [.induced d] [realParameterSystem.dual (.induced e)]).denominator (1 + z) =
      (realPairLFactor [.induced d] [realParameterSystem.dual (.induced e)]).denominator z := by
  rw [pairL_denominator, pairL_denominator, realInducedPairCoarseGammaRatio,
    gammaComplex_denominator_recurrence (coarseArgument₁ d e z),
    gammaComplex_denominator_recurrence (coarseArgument₂ d e z)]
  have h₁ : coarseArgument₁ d e (1 + z) = coarseArgument₁ d e z + 1 := by
    simp only [coarseArgument₁]
    ring
  have h₂ : coarseArgument₂ d e (1 + z) = coarseArgument₂ d e z + 1 := by
    simp only [coarseArgument₂]
    ring
  rw [h₁, h₂]
  ring

private theorem coarseGammaRatio_differentiable (d e : ComplexCharacterData) :
    Differentiable ℂ (realInducedPairCoarseGammaRatio d e) := by
  unfold realInducedPairCoarseGammaRatio coarseArgument₁ coarseArgument₂
  fun_prop

private theorem coarseGammaRatio_zero_of_double {d e : ComplexCharacterData}
    (hz : 0 ≤ (d.exponent - e.exponent).re) (hp : realInducedPairCharacterPoleOrder d e = 2) :
    realInducedPairCoarseGammaRatio d e 0 = 0 := by
  obtain ⟨hw, he⟩ := realInducedPair_double_characterPole hz hp
  rcases Int.natAbs_eq_natAbs_iff.mp hw with hw | hw
  · simp [realInducedPairCoarseGammaRatio, coarseArgument₁, he, hw]
  · simp [realInducedPairCoarseGammaRatio, coarseArgument₂, he, hw]

private theorem exists_choices (d e : ComplexCharacterData) : ∃ c : Choices, Valid d e c := by
  open RealRegularizedCrossingSymbols in
  exact ⟨⟨choice _ _, choice _ _, choice _ _, choice _ _⟩,
    validChoice _ _, validChoice _ _, validChoice _ _, validChoice _ _⟩

private theorem eventually_isGenericShift (d e : ComplexCharacterData) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), IsGenericShift d e z := by
  have hg (x y : RealCharacterData) :=
    RealRegularizedCrossingSymbols.eventually_generic (x.exponent - y.exponent) (pairParity y x)
      (b := 1) one_ne_zero
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hg (chB d) (chA e), hg (chA d) (chA e), hg (chB d) (chB e),
    hg (chA d) (chB e)] with z hbc hac hbd had hz
  have hn : z ≠ 0 := hz
  simpa only [IsGenericShift, one_mul] using
    And.intro (hbc hn) (And.intro (hac hn) (And.intro (hbd hn) (had hn)))

private abbrev Source (d e : ComplexCharacterData) := KF 4 (RealInducedSwapGeneric.source d e)
private abbrev Target (d e : ComplexCharacterData) := KF 4 (RealInducedSwapGeneric.expanded e d)

/-- A weakly analytic, locally finite extension of the normalized four-character formula
on the closed right half-plane. The Haar and epsilon factors are separate scalar factors. -/
theorem real_inducedPair_normalized_fourCrossings_analytic (d e : ComplexCharacterData)
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re) :
    ∃ T : ℂ → Source d e →ₗ[ℂ] Target d e,
      (∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) ∧
      (∀ f, ∃ S : Submodule ℂ (Target d e), FiniteDimensional ℂ S ∧ ∀ z, T z f ∈ S) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ hg : IsGenericShift d e z,
        T z = (realInducedPairCoarseGammaRatio d e z * realInducedPairReciprocalGamma d e 1 z /
          realInducedPairReciprocalGamma d e 0 z) •
          RealInducedSwapShifted.rawMap d e (genericFourCrossings hg) := by
  obtain ⟨Qd, hQd, hQd₀, hD⟩ := realInducedPair_unshiftedGamma_factor hp hq hz
  have hQd' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Qd z ≠ 0 :=
    (hQd.continuousAt.eventually_ne hQd₀).filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  by_cases hPole : RealInducedPairCharacterPole d e
  · obtain ⟨c, hc, _, hcan⟩ := exists_real_inducedPair_cancellation_of_characterPole hp hq hz hPole
    obtain ⟨Qe, hQe, _, hE⟩ := realInducedPair_shiftedGamma_factor hc
    let n := realInducedPairCharacterPoleOrder d e
    have ho : n = 1 ∨ n = 2 := by
      dsimp [n, realInducedPairCharacterPoleOrder]
      rw [ite_eq_left hPole]
      split_ifs <;> simp
    obtain ⟨P, hP, hPfactor⟩ : ∃ P : ℂ → ℂ, AnalyticAt ℂ P 0 ∧
        ∀ z, realInducedPairCoarseGammaRatio d e z = z ^ (n - 1) * P z := by
      rcases ho with hn | hn
      · exact ⟨_, (coarseGammaRatio_differentiable d e).analyticAt 0,
          fun z => by simp [hn]⟩
      · let P := realInducedPairCoarseGammaRatio d e
        have hP₀ : P 0 = 0 := coarseGammaRatio_zero_of_double hz hn
        have hdiff : Differentiable ℂ (dslope P 0) := by
          rw [← differentiableOn_univ]
          exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
            (coarseGammaRatio_differentiable d e).differentiableOn
        refine ⟨dslope P 0, hdiff.analyticAt 0, fun z => ?_⟩
        simpa [hn] using (sub_smul_dslope_of_zero hP₀ z).symm
    let a (z : ℂ) := P z * Qe z / Qd z
    have ha : AnalyticAt ℂ a 0 := (hP.mul hQe).div hQd hQd₀
    refine ⟨fun z => a z • normalizedMap d e c hc z, ?_, ?_, ?_⟩
    · intro f ℓ
      simpa only [LinearMap.smul_apply, map_smul, smul_eq_mul] using
        ha.fun_mul (normalizedMap_analytic d e c hc hcan f ℓ)
    · intro f
      obtain ⟨S, hS, hf⟩ := normalizedMap_exists_finite_range d e c hc f
      exact ⟨S, hS, fun z => S.smul_mem (a z) (hf z)⟩
    · filter_upwards [eventually_isGenericShift d e, hQd', hne] with z hg hzD hz₀
      refine ⟨hg, ?_⟩
      rw [normalizedMap, removeSimplePole_of_ne _ _ hz₀,
        rawMap_eq_scaled_generic d e c hc hz₀ hg, smul_smul, smul_smul, hE, hD, hPfactor]
      have hn : n - 1 + 1 = n := by omega
      have hpz : z ^ n = z ^ (n - 1) * z := by rw [← pow_succ, hn]
      change _ = (z ^ (n - 1) * P z * (z ^ totalOrder c * Qe z) / (z ^ n * Qd z)) • _
      congr 1
      dsimp [a]
      rw [hpz]
      field_simp [hz₀, hzD, pow_ne_zero _ hz₀]
  · obtain ⟨c, hc⟩ := exists_choices d e
    obtain ⟨Qe, hQe, _, hE⟩ := realInducedPair_shiftedGamma_factor hc
    have hd : realInducedPairCharacterPoleOrder d e = 0 := by simp [realInducedPairCharacterPoleOrder, hPole]
    let a (z : ℂ) := realInducedPairCoarseGammaRatio d e z * Qe z / Qd z
    have ha : AnalyticAt ℂ a 0 := ((coarseGammaRatio_differentiable d e).analyticAt 0).mul hQe |>.div hQd hQd₀
    refine ⟨fun z => a z • RealInducedSwapRegularizedFamily.rawMap d e c z, ?_, ?_, ?_⟩
    · intro f ℓ
      simpa only [LinearMap.smul_apply, map_smul, smul_eq_mul] using
        ha.fun_mul (rawMap_analytic d e c hc f ℓ)
    · intro f
      obtain ⟨S, hS, hf⟩ := rawMap_exists_finite_range d e c f
      exact ⟨S, hS, fun z => S.smul_mem (a z) (hf z)⟩
    · filter_upwards [eventually_isGenericShift d e, hne] with z hg hz₀
      refine ⟨hg, ?_⟩
      rw [rawMap_eq_scaled_generic d e c hc hz₀ hg, smul_smul, hE, hD, hd, pow_zero, one_mul]
      congr 1
      dsimp [a]
      ring

end Langlands.NormalizedIntertwining.Archimedean
