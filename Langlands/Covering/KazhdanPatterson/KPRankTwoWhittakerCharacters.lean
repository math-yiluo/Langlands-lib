import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Representation.Conductor.PrincipalCongruence

/-! # The finite-level quasicharacters for Kazhdan–Patterson §II.3 -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open KTheory (placeCompletion)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K]

local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- The principal congruence subgroup of `GL₂(O_v)` for an ideal of `O_v`, included in
    the group over the completion. -/
abbrev kpRankTwoWhittakerPrincipalCongruence (v : FinitePlace K) (I : Ideal (O (.inl v))) :
    Subgroup (GeneralLinear 2 (placeCompletion K (.inl v))) :=
  Langlands.Conductor.principalCongruenceSubgroup (O (.inl v)) 1 I

variable {n : ℕ} {A : Type w} [CommGroup A]

/-- The ideals at the finite places of `S`, with splittings over the corresponding
    principal congruence subgroups. The source uses the local ideals `𝔄 O_v` and the
    Kubota splittings. -/
structure KPRankTwoWhittakerLevels
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      O (kpNumberFieldTamePlaces (K := K) n) 2) A) (S : Finset (FinitePlace K)) where
  tameAway (v : FinitePlace K) (hv : v ∉ S) : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n
  idealAt (v : {v : FinitePlace K // v ∈ S}) : Ideal (O (.inl v.val))
  splitAt (v : {v : FinitePlace K // v ∈ S}) :
    kpRankTwoWhittakerPrincipalCongruence v.val (idealAt v) →*
    (D.localCocycle (.inl v.val)).Extension
  projection_splitAt (v : {v : FinitePlace K // v ∈ S})
      (x : kpRankTwoWhittakerPrincipalCongruence v.val (idealAt v)) :
    projection (D.localCocycle (.inl v.val)) (splitAt v x) = x.val

variable {S : Finset (FinitePlace K)}

/-- The lifted principal congruence group at a finite place in `S` and the
    integral lift of the adelic datum at a finite place outside `S`. -/
def KPRankTwoWhittakerLevels.localLevel
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      O (kpNumberFieldTamePlaces (K := K) n) 2) A)
    (L : KPRankTwoWhittakerLevels (n := n) (A := A) D S) (v : FinitePlace K) :
    Subgroup (D.localCocycle (.inl v)).Extension :=
  letI := Classical.propDecidable (v ∈ S)
  if hv : v ∈ S then (L.splitAt ⟨v, hv⟩).range else D.liftedLevel (.inl v)

/-- A character is trivial on the intersections of its domain with the finite
    lifted levels, embedded at their respective places. -/
def IsTrivialOnKPRankTwoWhittakerLevels
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      O (kpNumberFieldTamePlaces (K := K) n) 2) A)
    (L : KPRankTwoWhittakerLevels (n := n) (A := A) D S) {H : Subgroup D.cocycle.Extension}
    (χ : H →* ℂˣ) : Prop :=
  letI := Classical.decEq (KTheory.NumberFieldPlace K)
  ∀ (v : FinitePlace K) (x : KPRankTwoWhittakerLevels.localLevel D L v)
      (hx : D.localEmbedding (.inl v) x.val ∈ H),
    χ ⟨D.localEmbedding (.inl v) x.val, hx⟩ = 1

/-- Membership in the finite-level family `Ω_ε(𝔄)` of §II.3, p. 128, at `r = 2` and
    `c = 0`. The quasicharacter restricts to the faithful coefficient character
    `ε` and is trivial on the intersections with the lifted finite levels. -/
def IsKPRankTwoFiniteLevelCharacter [NeZero n]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      O (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (L : KPRankTwoWhittakerLevels (n := n) (A := A) D S) (ε : A →* ℂˣ)
    (ω : kpPowerCenterPreimage (K := K) (r := 2) (n := n) (A := A) D 0 →* ℂˣ) : Prop :=
  letI := D.adelicTopology
  Function.Injective ε ∧ Continuous ω ∧
    (∀ a : A, ω ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D 0 a⟩ = ε a) ∧
    IsTrivialOnKPRankTwoWhittakerLevels D L ω

/-- Membership in `Ω_ε(𝔄) ∩ Ω` at `r = 2` and `c = 0`. The inducing condition
    of §II.1 adds triviality on the intersection with the lifted rational
    diagonal torus. This additional restriction is used for the extension
    on p. 129 and for the choice of quasicharacter on p. 131. -/
def IsKPRankTwoWhittakerCharacter [NeZero n]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      O (kpNumberFieldTamePlaces (K := K) n) 2) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    (L : KPRankTwoWhittakerLevels (n := n) (A := A) D S)
    (σ : RationalGL K 2 →* D.cocycle.Extension) (ε : A →* ℂˣ)
    (ω : kpPowerCenterPreimage (K := K) (r := 2) (n := n) (A := A) D 0 →* ℂˣ) : Prop :=
  Function.Injective ε ∧ IsKPEisensteinCharacter (K := K) (r := 2) (n := n) (A := A) D 0 σ ε ω ∧
    IsTrivialOnKPRankTwoWhittakerLevels D L ω

end Langlands.KazhdanPatterson
