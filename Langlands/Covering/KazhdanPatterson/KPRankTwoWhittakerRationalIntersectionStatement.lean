import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTorus
import Langlands.Global.Arithmetic.SUnitIndex

/-! # The rational intersection of the rank-two Whittaker inducing torus -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open Langlands.ClassFieldTheory.Global (ideleCoordinate localPowers)
open Langlands.Global.Arithmetic.SUnitIndex (sUnits)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u w

/-- Coordinate form of the description of `p(H*_k ∩ H̃_{*,𝔸})` in §II.3, p. 129.
    If the ring of `S`-integers is principal, a lifted rational diagonal lies in the
    inducing torus precisely when both coordinates are global `n`-th powers times
    `S`-units, with the first of those units an `n`-th power at each place of `S`. -/
def KPRankTwoWhittakerRationalIntersectionStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n] (A : Type w) [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel
      (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)
    (S : Finset (FinitePlace K)),
    IsPrincipalIdealRing (Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K) →
    ∀ (σ : RationalGL K 2 →* D.cocycle.Extension),
      (∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ) →
      ∀ t : Fin 2 → Kˣ,
        σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) ∈ kpRankTwoWhittakerAdelicTorus D S ↔
          ∃ (b : Fin 2 → Kˣ) (e : Fin 2 → sUnits K S),
            (∀ i, t i = b i ^ n * (e i : Kˣ)) ∧
              ∀ v ∈ S, ideleCoordinate v
                (NumberField.IdeleGroup.unitEmbedding (𝓞 K) K (e 0 : Kˣ)) ∈ localPowers v n

end Langlands.KazhdanPatterson
