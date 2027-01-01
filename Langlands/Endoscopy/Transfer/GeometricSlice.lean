import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

/-! # Geometric transporters between twisted semisimple slices -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- A geometric transporter of nearby points on two slices in the same geometric
semisimple class transports the base points by the very same conjugation. -/
def GeometricSliceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (θ : G ≅ G),
    IsConnectedReductive G → FiniteGeometricOuterOrder θ →
    ∀ p q : rationalPoints G, TwistedSemisimple θ p → geometricConjugate θ p q →
    let C := (rationalTwist θ).centralizer
    let b := toAlgebraicClosure F
    let e := baseChangeBasePoint b G
    let A := rationalTwist ((GroupScheme.baseChange b).mapIso θ)
    ∃ U : Set (rationalPoints G), IsOpen U ∧ 1 ∈ U ∧
      ∀ z ∈ C p, (∃ a ∈ C p, a⁻¹ * z * a ∈ U) →
      ∀ w ∈ C q, (∃ a ∈ C q, a⁻¹ * w * a ∈ U) →
      ∀ g, A.conj g (e (z * p)) = e (w * q) → A.conj g (e p) = e q

end Langlands.Endoscopy.Transfer.Descent
