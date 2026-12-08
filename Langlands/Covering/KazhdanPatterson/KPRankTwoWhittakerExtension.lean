import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerCharacters
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTorus

/-! # Finite-level extension to the rank-two adelic inducing torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] {A : Type w} [CommGroup A] {S : Finset (FinitePlace K)}

/-- The extension `ω_*` in the rank-two construction of §II.3 is a quasicharacter of
    the inducing torus agreeing with `ω` on the power torus, trivial on the lifted
    rational intersection, and trivial on the intersections with the lifted finite
    levels. -/
def IsKPRankTwoWhittakerExtension
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (L : KPRankTwoWhittakerLevels D S) (σ : RationalGL K 2 →* D.cocycle.Extension)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ)
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ) : Prop :=
  (∃ h : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S,
    IsKPStarCharacter D 0 σ (kpRankTwoWhittakerAdelicTorus D S) h ω ωStar) ∧
      IsTrivialOnKPRankTwoWhittakerLevels D L ωStar

end Langlands.KazhdanPatterson
