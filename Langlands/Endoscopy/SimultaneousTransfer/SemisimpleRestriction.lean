import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates

open CategoryTheory AlgebraicGeometry
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped CategoryTheory.MonObj PointInstances
universe u

/-- At a point of a twisted Levi whose ambient image is strongly regular,
the adjoint action in the Levi preserves a geometric Borel pair. -/
def LeviSemisimpleDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β) (y : rationalPoints M),
    Nonempty (RegularModel α (L.chart.j y)) → TwistedSemisimple β y

end Langlands.Endoscopy.SimultaneousTransfer
