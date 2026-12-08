import Langlands.Covering.CentralCoverAutomorphicForms
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerCharacters
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTorus

/-! # The finite local section choices in the rank-two example -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {A : Type w} [CommGroup A] {S : Finset (FinitePlace K)}

/-- The lift of the local upper unipotent subgroup, obtained by intersecting the
    rank-two adelic unipotent lift with the local cover. -/
def kpRankTwoWhittakerLocalUnipotent
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    (v : NumberFieldPlace K) : Subgroup (D.localCocycle v).Extension :=
  letI := D.adelicTopology
  letI := Classical.decEq (NumberFieldPlace K)
  ((U.lift (a := 1) (b := 1) rfl).range).comap (D.localEmbedding v)

/-- At places in `S` the local section is invariant under the lifted congruence
    subgroup, is supported in `B̃_{*,v} L_v^*(𝔄) w₀`, and has value `1` at `w₀`.
    Outside `S` each finite local section is invariant under the lifted integral
    level and has value `1` at the identity. -/
def IsKPRankTwoWhittakerTestFamily
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
    (L : KPRankTwoWhittakerLevels D S)
    (w₀ : ∀ v : {v : FinitePlace K // v ∈ S}, (D.localCocycle (.inl v.val)).Extension)
    (F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ) : Prop :=
  (∀ v : FinitePlace K, IsRightInvariantUnder
    (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v))) ∧
  (∀ v : FinitePlace K, v ∉ S → F (.inl v) 1 = 1) ∧
  ∀ v : {v : FinitePlace K // v ∈ S},
    projection (D.localCocycle (.inl v.val)) (w₀ v) =
        GeneralLinear.permutation 2 (placeCompletion K (.inl v.val)) Fin.revPerm ∧
      F (.inl v.val) (w₀ v) = 1 ∧
      ∀ g ∈ Function.support (F (.inl v.val)),
        ∃ t ∈ kpRankTwoWhittakerLocalTorus D S (.inl v.val),
          ∃ u ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v.val),
            ∃ k ∈ KPRankTwoWhittakerLevels.localLevel D L v.val, g = t * u * k * w₀ v

end Langlands.KazhdanPatterson
