import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtension

/-! # Existence of the rank-two finite-level character extension -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- Every diagonal entry of a matrix in the principal congruence subgroup at `S`
    is an `n`-th power. This is the consequence for diagonal matrices of the
    principal-unit hypothesis in §II.3, p. 128. -/
def IsKPRankTwoWhittakerPowerLevel
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      O (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))
    (S : Finset (FinitePlace K)) (L : KPRankTwoWhittakerLevels D S) : Prop :=
  ∀ (v : {v : FinitePlace K // v ∈ S}) (t : Fin 2 → (placeCompletion K (.inl v.val))ˣ),
    GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v.val)) t ∈
        kpRankTwoWhittakerPrincipalCongruence v.val (L.idealAt v) →
      ∀ i, ∃ a : (placeCompletion K (.inl v.val))ˣ, a ^ n = t i

/-- The extension assertion at a given adelic cocycle datum and rational lift.
    The source cover and rational lift are specified in
    `KPRankTwoWhittakerExtensionStatement`. -/
def KPRankTwoWhittakerExtensionAt
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      O (kpNumberFieldTamePlaces (K := K) n) 2) (rootsOfUnity n K))
    (σ : RationalGL K 2 →* D.cocycle.Extension) : Prop :=
  ∀ [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
    ∀ (S : Finset (FinitePlace K)),
      IsPrincipalIdealRing (Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K) →
      ∀ (L : KPRankTwoWhittakerLevels D S), IsKPRankTwoWhittakerPowerLevel D S L →
        ∀ (ε : rootsOfUnity n K →* ℂˣ) (ω : kpPowerCenterPreimage D 0 →* ℂˣ),
          IsKPRankTwoWhittakerCharacter D L σ ε ω →
          ∃ ωStar, IsKPRankTwoWhittakerExtension D L σ ω ωStar

/-- In the rank-two example of §II.3, every quasicharacter in `Ω_ε(𝔄) ∩ Ω` for the
    cover with `c = 0` extends to the larger inducing torus with the same finite
    restrictions and trivial on the lifted rational intersection. Membership in `Ω`
    is triviality on the intersection of the covered power torus with the lifted
    rational diagonal (§II.1, p. 107). -/
def KPRankTwoWhittakerExtensionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K)),
    KPRankTwoWhittakerExtensionAt
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor)

end Langlands.KazhdanPatterson
