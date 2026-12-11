import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussExpansionLocalIntegral

/-! # The local data of the rank-two Gauss sum expansion -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoGaussExpansion

open Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.Covering.CentralCover (IsRightInvariantUnder)
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)

attribute [local instance] trivialCoefficientAction

universe u

/-- The local data of §II.3 at the finite places: the levels, the extension `ω_*`, the faithful
coefficient character `ε`, the test sections `F`, the unipotent lifts `u` and the Weyl lifts
`w₀`, with the properties used in the evaluation of the local Jacquet integrals. -/
structure SectionData {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
      (rootsOfUnity n K))
    (S : Finset (FinitePlace K)) where
  L : KPRankTwoWhittakerLevels D S
  hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D)
  ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ
  ε : rootsOfUnity n K →* ℂˣ
  F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ
  u : ∀ v : FinitePlace K,
    Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension
  w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension
  hε : ∀ (a : rootsOfUnity n K)
    (h : inl D.cocycle a ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, h⟩ = ε a
  hFtorus : ∀ (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
    x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
      F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g
  hFright : ∀ v : FinitePlace K, IsRightInvariantUnder
    (KPRankTwoWhittakerLevels.localLevel D L v) (F (.inl v))
  hu : ∀ v x, projection (D.localCocycle (.inl v)) (u v x) =
    transvectionUnit fin2_zero_ne_one (Multiplicative.toAdd x)
  hw₀ : ∀ v, projection (D.localCocycle (.inl v)) (w₀ v) =
    GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm
  hFunip : ∀ v x g, F (.inl v) (u v x * g) = F (.inl v) g
  hL : IsTrivialOnKPRankTwoWhittakerLevels D L ωStar
  hεinj : Function.Injective ε
  hF1 : ∀ v : FinitePlace K, v ∉ S → F (.inl v) 1 = 1
  hw₀L : ∀ v : FinitePlace K, v ∉ S → w₀ v ∈ D.liftedLevel (.inl v)

end Langlands.KazhdanPatterson.KPRankTwoGaussExpansion
