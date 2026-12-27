import Langlands.TraceFormula.Local.EquisingularJ

/-! # Openness of equisingularity and equality of neutral point groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- Over a fixed twisted Levi chart, the positive Jacobian locus is
equisingular, with the same rational neutral centralizer on both sides. -/
def EquisingularNeighborhoodLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β),
    let E := fun (y : rationalPoints M) (B : PointCentralizer α (L.chart.j y)) =>
      ∃ j : identityComponent B.Z ⟶ M, j ≫ L.levi ≫ L.incl = identityComponentι B.Z ≫ B.i
    (∀ y, Nonempty (PointCentralizer α (L.chart.j y))) ∧
    (∀ y (B : PointCentralizer α (L.chart.j y)), E y B ↔ 0 < L.jac y) ∧
    ∀ p (C : PointCentralizer α (L.chart.j p)), E p C →
      ∀ᶠ y in 𝓝 p, ∀ B : PointCentralizer α (L.chart.j y), E y B ∧
        ∀ A : PointCentralizer β y, neutralPoints B.i =
          (neutralPoints A.i).map L.chart.i.toMonoidHom

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EquisingularNeighborhoodLaws
