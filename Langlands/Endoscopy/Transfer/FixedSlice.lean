import Langlands.Endoscopy.Weighted.UniformOuterSupport

/-! # A fixed neighborhood for twisted semisimple descent -/

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Descent
open Langlands.GroupScheme QuotientIntegration SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
universe u

/-- One neighborhood works for all compact sets. Conjugators between points
of its centralizer slice must stabilize the semisimple point itself. -/
def FixedSliceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (θ : G ≅ G) (p : rationalPoints G) (m : SemisimpleModel θ p),
    IsConnectedReductive G → FiniteGeometricOuterOrder θ →
    let C := (rationalTwist θ).centralizer p
    ∃ U : Set (rationalPoints G), IsOpen U ∧ 1 ∈ U ∧
      (∀ a ∈ C, ∀ z ∈ U, a⁻¹ * z * a ∈ U) ∧
      (∀ z ∈ U, z ∈ C → ∀ w ∈ U, w ∈ C →
        ∀ g, (rationalTwist θ).conj g (z * p) = w * p → g ∈ C) ∧
      ∀ H : Subgroup (rationalPoints G), neutralPoints m.i ≤ H →
        ∀ K : Set (rationalPoints G), IsCompact K →
          ∃ T : Set (LeftQuotient H), IsCompact T ∧
            ∀ z ∈ U, z ∈ C → ∀ g, (rationalTwist θ).conj g (z * p) ∈ K → leftQuotientMap H g ∈ T

end Langlands.Endoscopy.Transfer.Descent
