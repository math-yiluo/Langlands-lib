import Langlands.Representation.NormalizedIntertwining.AdjacentSliceComparison
import Langlands.Representation.NormalizedIntertwining.CompactChartTranslation

/-! # Transport of adjacent slice numerators to full parameters -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel Plancherel.UnramifiedOperatorFamily
open scoped _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {i j : Fin B.length}

namespace RationalFamily

variable (Q : RationalFamily π (permutedBlocks (Equiv.swap i j) π) (adjacentSlice i)
  (fun z => permutedParameter (Equiv.swap i j) (adjacentSlice i z)))

private def sliceChartPullback (χ : ParameterCharacter T (Fin B.length)) :
    CompactChart T B π →ₗ[ℂ]
      CompactChart T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) :=
  Q.chartNumerator (pullbackParameterCharacter (adjacentDifferenceCoordinates T i j)
    (adjacentDifferenceCoordinates_kernel T i j) χ)

private theorem sliceChartPullback_polynomial :
    letI := T.topology
    IsPolynomialOperatorOn Set.univ (fun χ => sliceChartPullback Q χ.val) :=
  isPolynomialOperatorOn_pullbackParameter (adjacentDifferenceCoordinates T i j)
    (adjacentDifferenceCoordinates_kernel T i j) Q.chartNumerator_polynomial

private theorem sliceChartPullback_parameterPoint (hij : i ≠ j) (s : Fin B.length → ℂ) :
    sliceChartPullback Q (parameterPoint T s) =
      Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) := by
  rw [sliceChartPullback, pullbackParameterCharacter_adjacentDifference T hij]

private def sliceNumeratorTransport (s : Fin B.length → ℂ) :
    induced T B π s →ₗ[ℂ]
      induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π)
        (permutedParameter (Equiv.swap i j) s) :=
  let t := adjacentSlice i (adjacentDifference i j s)
  let e := extendParameterEquiv (permutedBlocks (Equiv.swap i j) π)
    (permutedParameter (Equiv.swap i j) t) (permutedParameter (Equiv.swap i j) s)
  e.toLinearMap.comp
    ((Q.num (adjacentDifference i j s)).toLinearMap.comp (extendParameterEquiv π s t).toLinearMap)

private theorem sliceNumeratorTransport_chart (hij : i ≠ j) (s : Fin B.length → ℂ)
    (f : induced T B π s) :
    compactRestriction (sliceNumeratorTransport Q s f) =
      sliceChartPullback Q (parameterPoint T s) (compactRestriction f) := by
  simp only [sliceNumeratorTransport, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Representation.IntertwiningMap.toLinearMap_apply, compactRestriction_extendParameterEquiv,
    Q.chart, sliceChartPullback_parameterPoint Q hij]

set_option maxHeartbeats 600000 in
private theorem sliceNumeratorTransport_commutes (hij : i ≠ j) {s₀ : Fin B.length → ℂ}
    (h : ∀ᶠ s in 𝓝 s₀,
      ∃ A : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π)
          (permutedParameter (Equiv.swap i j) s),
        ∀ f, compactRestriction (A f) =
          Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) (compactRestriction f))
    (s : Fin B.length → ℂ) (g : GeneralLinear N F.Carrier) (f : induced T B π s) :
    letI := T.topology
    sliceNumeratorTransport Q s ((induced T B π s).representation g f) =
      (induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π)
        (permutedParameter (Equiv.swap i j) s)).representation g
        (sliceNumeratorTransport Q s f) := by
  let := T.topology
  let U := induced T B π
  let V := fun t => induced T (permutedShape B (Equiv.swap i j))
    (permutedBlocks (Equiv.swap i j) π) (permutedParameter (Equiv.swap i j) t)
  let L := sliceNumeratorTransport Q
  let C := sliceChartPullback Q
  let D := compactChartTranslation π (Equiv.refl (Fin B.length)) g
  let E := compactChartTranslation (permutedBlocks (Equiv.swap i j) π) (Equiv.swap i j).symm g
  let v := compactRestriction f
  have hl (t : Fin B.length → ℂ) (fₜ : induced T B π t) :
      C (parameterPoint T t) (D (parameterPoint T t) (compactRestriction fₜ)) =
        compactRestriction (L t ((U t).representation g fₜ)) := by
    rw [show D (parameterPoint T t) (compactRestriction fₜ) =
      compactRestriction ((U t).representation g fₜ) from
      compactChartTranslation_parameterPoint π (Equiv.refl _) g t fₜ]
    exact (sliceNumeratorTransport_chart Q hij t _).symm
  have hr (t : Fin B.length → ℂ) (fₜ : induced T B π t) :
      E (parameterPoint T t) (C (parameterPoint T t) (compactRestriction fₜ)) =
        compactRestriction ((V t).representation g (L t fₜ)) := by
    rw [show C (parameterPoint T t) (compactRestriction fₜ) =
      compactRestriction (L t fₜ) from (sliceNumeratorTransport_chart Q hij t fₜ).symm]
    exact compactChartTranslation_parameterPoint (permutedBlocks (Equiv.swap i j) π)
      (Equiv.swap i j).symm g t (L t fₜ)
  have hloc :
      (fun t => C (parameterPoint T t) (D (parameterPoint T t) v)) =ᶠ[𝓝 s₀]
        fun t => E (parameterPoint T t) (C (parameterPoint T t) v) := by
    filter_upwards [h] with t ht
    obtain ⟨A, hA⟩ := ht
    have hL (f' : induced T B π t) : L t f' = A f' := by
      apply compactRestriction_injective (permutedParameter (Equiv.swap i j) t)
      rw [sliceNumeratorTransport_chart Q hij t, sliceChartPullback_parameterPoint Q hij, hA]
    let fₜ := extendParameter f t
    have hv : compactRestriction fₜ = v := compactRestriction_extendParameter f t
    change C (parameterPoint T t) (D (parameterPoint T t) v) =
      E (parameterPoint T t) (C (parameterPoint T t) v)
    rw [← hv, hl, hr]
    simp only [hL]
    exact congrArg compactRestriction (Representation.IntertwiningMap.isIntertwining _ _ A g fₜ)
  have hD : IsPolynomialOperatorOn Set.univ (fun χ => D χ.val) :=
    compactChartTranslation_polynomial π (Equiv.refl _) g
  have hE : IsPolynomialOperatorOn Set.univ (fun χ => E χ.val) :=
    compactChartTranslation_polynomial (permutedBlocks (Equiv.swap i j) π)
      (Equiv.swap i j).symm g
  have hC : IsPolynomialOperatorOn Set.univ (fun χ => C χ.val) := sliceChartPullback_polynomial Q
  have he := polynomial_eq_at_parameters_of_eventuallyEq
    (f := fun χ => C χ (D χ v)) (g := fun χ => E χ (C χ v))
    (hC.apply (hD v)) (hE.apply (hC v)) hloc s
  change C (parameterPoint T s) (D (parameterPoint T s) (compactRestriction f)) =
    E (parameterPoint T s) (C (parameterPoint T s) (compactRestriction f)) at he
  rw [hl, hr] at he
  exact compactRestriction_injective (permutedParameter (Equiv.swap i j) s) he

/-- Pull a rational slice presentation back along the active parameter difference.
If the pulled-back chart numerator admits actual intertwining lifts on a
neighborhood of one complex parameter, the transported numerator is intertwining
at every complex parameter. -/
def adjacentSlicePullback (hij : i ≠ j) {s₀ : Fin B.length → ℂ}
    (h : ∀ᶠ s in 𝓝 s₀,
      ∃ A : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π)
          (permutedParameter (Equiv.swap i j) s),
        ∀ f, compactRestriction (A f) =
          Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) (compactRestriction f)) :
    RationalFamily π (permutedBlocks (Equiv.swap i j) π) id (permutedParameter (Equiv.swap i j)) where
  den := pullbackRegularParameter (adjacentDifferenceCoordinates T i j)
    (adjacentDifferenceCoordinates_kernel T i j) Q.den
  den_ne_zero := by
    obtain ⟨z, hz⟩ := Q.den_ne_zero
    refine ⟨adjacentSlice i z, ?_⟩
    simpa only [regularEval, pullbackRegularParameter_apply,
      pullbackParameterCharacter_adjacentDifference T hij, adjacentDifference_slice hij] using hz
  chartNumerator := sliceChartPullback Q
  chartNumerator_polynomial := sliceChartPullback_polynomial Q
  num s :=
    letI := T.topology
    (sliceNumeratorTransport Q s).intertwiningMap_of_isIntertwiningMap _ _
      (sliceNumeratorTransport_commutes Q hij h s)
  chart s f := sliceNumeratorTransport_chart Q hij s f

@[simp]
theorem adjacentSlicePullback_denAt (hij : i ≠ j) {s₀ : Fin B.length → ℂ}
    (h : ∀ᶠ s in 𝓝 s₀,
      ∃ A : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π)
          (permutedParameter (Equiv.swap i j) s),
        ∀ f, compactRestriction (A f) =
          Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) (compactRestriction f))
    (s : Fin B.length → ℂ) :
    (Q.adjacentSlicePullback hij h).denAt s = Q.denAt (adjacentDifference i j s) := by
  simp only [denAt, adjacentSlicePullback, regularEval, pullbackRegularParameter_apply,
    pullbackParameterCharacter_adjacentDifference T hij]

@[simp]
theorem adjacentSlicePullback_chartNumerator (hij : i ≠ j) {s₀ : Fin B.length → ℂ}
    (h : ∀ᶠ s in 𝓝 s₀,
      ∃ A : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π)
          (permutedParameter (Equiv.swap i j) s),
        ∀ f, compactRestriction (A f) =
          Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) (compactRestriction f))
    (s : Fin B.length → ℂ) :
    (Q.adjacentSlicePullback hij h).chartNumerator (parameterPoint T s) =
      Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) :=
  sliceChartPullback_parameterPoint Q hij s

end RationalFamily

end Langlands.NormalizedIntertwining
