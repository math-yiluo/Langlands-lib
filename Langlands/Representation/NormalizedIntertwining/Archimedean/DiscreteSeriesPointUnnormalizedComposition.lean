import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDeepCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone

/-!
# Length-additive composition of unnormalized operators

The composition of two meromorphic presentations is a presentation of
the product permutation when the inversion lengths add. Absolute
convergence in a common chamber permits Fubini there.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis MeasureTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem exists_decreasing_parameter (l : ℕ) (c : ℝ) :
    ∃ t : Fin l → ℂ, ∀ i j, i < j → c < (t i - t j).re := by
  refine ⟨fun i => ((-(max c 0 + 1) * (i.val : ℝ) : ℝ) : ℂ), fun i j hij => ?_⟩
  have hg : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have h₀ : 0 ≤ max c 0 := le_max_right _ _
  have h₁ : c ≤ max c 0 := le_max_left _ _
  rw [Complex.sub_re]
  change c < -(max c 0 + 1) * (i.val : ℝ) - -(max c 0 + 1) * (j.val : ℝ)
  nlinarith [mul_nonneg (show 0 ≤ max c 0 + 1 by linarith)
    (show 0 ≤ (j.val : ℝ) - (i.val : ℝ) - 1 by linarith)]

variable {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {N : ℕ} {B : BlockShape N} {π : Blocks F B} {σ τ : Equiv.Perm (Fin B.length)}

set_option maxHeartbeats 4200000 in
/-- The chart numerator obtained by composing a length-additive pair
gives the unnormalized integral of the product permutation. -/
theorem exists_compPermuted_isUnnormalizedPresentation (hI : InducedDeepConeIntegrabilityFor F)
    {μ : AdditiveHaarMeasure F} (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    (hP : IsUnnormalizedPresentation μ σ π P)
    (hQ : IsUnnormalizedPresentation (B := permutedShape B σ) μ τ (permutedBlocks σ π) Q) :
    ∃ (s₀ : Fin B.length → ℂ) (hs₀ : P.IsRegularAt s₀)
      (hs₁ : Q.IsRegularAt (permutedParameter σ s₀)),
      IsUnnormalizedPresentation μ (τ * σ) π
        (P.compPermuted Q (fun i => (hπ (σ⁻¹ i)).2) hs₀ hs₁) := by
  classical
  obtain ⟨cP, hP⟩ := hP
  obtain ⟨cQ, hQ⟩ := hQ
  obtain ⟨cI, hInt⟩ := hI μ N B π hπ (τ * σ)
  let c := max cI (max cP cQ)
  have hcP : cP ≤ c := (le_max_left cP cQ).trans (le_max_right cI _)
  have hcQ : cQ ≤ c := (le_max_right cP cQ).trans (le_max_right cI _)
  have hSplit := (permutationInversions_mul_of_length_additive τ σ hlen).1
  let Deep (t : Fin B.length → ℂ) : Prop :=
    ∀ q ∈ permutationInversions B.length (τ * σ), c < (t q.1 - t q.2).re
  have hFirst (t : Fin B.length → ℂ) (ht : Deep t) :
      P.IsRegularAt t ∧ IsIntertwiningIntegral μ σ π t (P.value t) := by
    refine hP t fun q hq => hcP.trans_lt (ht q ?_)
    rw [hSplit]
    exact Finset.mem_union_left _ hq
  have hSecond (t : Fin B.length → ℂ) (ht : Deep t) :
      Q.IsRegularAt (permutedParameter σ t) ∧
        IsIntertwiningIntegral (B := permutedShape B σ) μ τ (permutedBlocks σ π)
        (permutedParameter σ t) (Q.value (permutedParameter σ t)) := by
    refine hQ (permutedParameter σ t) fun q hq =>
      hcQ.trans_lt (ht (permutationOnPairs σ.symm q) ?_)
    rw [hSplit]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
  obtain ⟨t₀, ht₀⟩ := exists_decreasing_parameter B.length c
  have hd₀ : Deep t₀ := fun q hq => ht₀ q.1 q.2 ((mem_permutationInversions_iff _ _ _).mp hq).1
  let hadm (i : Fin (permutedShape B σ).length) := (hπ (σ⁻¹ i)).2
  let hPs := (hFirst t₀ hd₀).1
  let hQs := (hSecond t₀ hd₀).1
  refine ⟨t₀, hPs, hQs, c, fun t ht => ?_⟩
  obtain ⟨hPt, hPInt⟩ := hFirst t ht
  obtain ⟨hQt, hQInt⟩ := hSecond t ht
  refine ⟨P.compPermuted_isRegularAt Q hadm hPs hQs hPt hQt, ?_⟩
  rw [MeromorphicFamily.compPermuted_value]
  exact hPInt.compPermuted hlen hQInt (hInt t fun q hq => (le_max_left cI _).trans_lt (ht q hq))

theorem unnormalizedPresentationCompositionFor_of_deepCone (hI : InducedDeepConeIntegrabilityFor F) :
    UnnormalizedPresentationCompositionFor F := by
  intro μ n B π hπ τ σ hlen hP hQ
  obtain ⟨P, hP⟩ := hP
  obtain ⟨Q, hQ⟩ := hQ
  have hCount : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ := by
    simpa only [permutationInversionCount_eq_card_permutationInversions] using hlen
  obtain ⟨_, hPs, hQs, h⟩ := exists_compPermuted_isUnnormalizedPresentation hI hπ hCount hP hQ
  exact ⟨P.compPermuted Q (fun i => (hπ (σ⁻¹ i)).2) hPs hQs, h⟩

/-- Meromorphic composition of unnormalized operators for length-additive
products over the real and complex fields. -/
def LengthAdditiveUnnormalizedCompositionStatement : Prop :=
  UnnormalizedPresentationCompositionFor ℝ ∧ UnnormalizedPresentationCompositionFor ℂ

theorem lengthAdditiveUnnormalizedComposition : LengthAdditiveUnnormalizedCompositionStatement :=
  ⟨unnormalizedPresentationCompositionFor_of_deepCone inducedDeepConeIntegrability.1,
    unnormalizedPresentationCompositionFor_of_deepCone inducedDeepConeIntegrability.2⟩

end Langlands.NormalizedIntertwining.Archimedean
