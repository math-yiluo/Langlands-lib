import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement
import Langlands.ClassFieldTheory.Global.LocalPowerIndex
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.NormApproximation.FinitePlaces

/-! # The rank-two inducing torus of Kazhdan–Patterson §II.3 -/

noncomputable section

set_option autoImplicit false

open Langlands.Global
open Langlands.ClassFieldTheory.Global (exponentMod localPowers)

universe u w

namespace Langlands.KazhdanPatterson

open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K]

/-- Diagonal coordinates of `H_{*,v}` in §II.3.
    At finite places of `S`, the first coordinate is an `n`-th power.
    At the other finite places, both orders are divisible by `n`.
    At infinity, use the whole diagonal torus. -/
def kpRankTwoWhittakerTorusCoordinates (n : ℕ) (S : Finset (FinitePlace K))
    (v : NumberFieldPlace K) : Subgroup (Fin 2 → (placeCompletion K v)ˣ) := by
  classical
  exact match v with
  | .inl v =>
    let e : (placeCompletion K (.inl v))ˣ →* (FiniteCompletion K v)ˣ :=
      Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom
    if v ∈ S then
      (localPowers v n).comap (e.comp (Pi.evalMonoidHom
        (fun _ : Fin 2 => (placeCompletion K (.inl v))ˣ) 0))
    else Subgroup.pi Set.univ (fun _ => (exponentMod v n).ker.comap e)
  | .inr _ => ⊤

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
variable (D : RestrictedProductCocycleData (adelicTameLinearLevel
  (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2) A)

/-- The preimage of the rank-two inducing torus in the local cover at `v`. -/
def kpRankTwoWhittakerLocalTorus (S : Finset (FinitePlace K)) (v : NumberFieldPlace K) :
    Subgroup (D.localCocycle v).Extension :=
  ((kpRankTwoWhittakerTorusCoordinates n S v).map
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v))).comap
      (projection (D.localCocycle v))

/-- The restricted product `H̃_{*,𝔸}` for the rank-two Whittaker calculation. -/
def kpRankTwoWhittakerAdelicTorus (S : Finset (FinitePlace K)) : Subgroup D.cocycle.Extension :=
  kpAdelicLocalProduct D (kpRankTwoWhittakerLocalTorus D S)

end Langlands.KazhdanPatterson
