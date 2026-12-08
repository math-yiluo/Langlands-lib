import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSum

/-! # The choice of representatives and modulus in the restricted Gauss sum -/

noncomputable section

open Langlands.GaloisCohomology (unitsPowIn)
open Langlands.Global
open Langlands.Global.HeckeFunctionalEquation (finiteAdditiveInclusion)
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- Field units that are `n`-th powers at the places in `S` and at infinity. -/
def kpGaussLocallyNthPowers (S : Finset (FinitePlace K)) (n : ℕ) : Subgroup Kˣ :=
  (⨅ v : ↥S, unitsPowIn K n (FiniteCompletion K v.val)) ⊓
    (⨅ w : InfinitePlace K, unitsPowIn K n (InfiniteCompletion K w))

/-- The units `Uₙ(𝔄)` of §II.3, where `S = S(𝔄)`. For a totally imaginary
    number field the infinite conditions are automatic. -/
def kpGaussModulusUnits (S : Finset (FinitePlace K)) (n : ℕ) : Subgroup (R[K, S])ˣ :=
  (kpGaussLocallyNthPowers S n).comap
    (Units.map (algebraMap (R[K, S]) K).toMonoidHom)

/-- The additive character used on pp. 129–131, with conductor the completed
    integer ring at all finite places outside `S`. -/
def IsKPRankTwoGaussAdditiveCharacter (ψ : AddChar (Adeles K) Circle)
    (S : Finset (FinitePlace K)) : Prop :=
  Continuous ψ ∧ (∀ x : K, ψ (diagonal K x) = 1) ∧ (∃ x, ψ x ≠ 1) ∧
    ∀ v ∉ S, ∀ x : FiniteCompletion K v,
      (∀ y : v.adicCompletionIntegers K, ψ (finiteAdditiveInclusion K v (x * y)) = 1) ↔
        x ∈ v.adicCompletionIntegers K

/-- Existence of the restricted representatives on p. 131 and independence of their
    choice. The equality under `Uₙ(𝔄)` is the invariance used in the proof of
    Proposition II.3.2 and in the indexing of the series on pp. 131–132. -/
def KPRankTwoGaussSumWellDefinedStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (S : Finset (FinitePlace K)),
    (∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
    ∀ (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle),
      IsKPRankTwoGaussAdditiveCharacter ψ S →
      ∀ (X c : R[K, S]) (hc : c ≠ 0),
        (∃ T, IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c T) ∧
        ∀ (u : kpGaussModulusUnits S n) (T T' : Finset R[K, S]),
          let c' := c * (u.val : R[K, S])
          IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c T →
          IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c' T' →
          kpRestrictedGaussSum hζ ε ψ S (X : K) c hc T =
            kpRestrictedGaussSum hζ ε ψ S (X : K) c'
              (mul_ne_zero hc (Units.ne_zero u.val)) T'

end Langlands.KazhdanPatterson
