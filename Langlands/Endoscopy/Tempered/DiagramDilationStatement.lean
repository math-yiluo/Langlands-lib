import Langlands.Endoscopy.Tempered.OrdinaryDilationStatement
import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Square dilation of the geometric support of ordinary transfer -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

/-- The row locus and the matching relation are invariant under common
square dilation. To establish homogeneity it suffices to compute the
relative factor on pairs admitting a diagram. -/
def DiagramDilationStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {K : Type} [Field K] [Algebra F K] [IsSepClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H), OrdinaryGeometry C D →
    (∀ (y : Space H) (a : Fˣ), a ^ 2 • y ∈ D.rows ↔ y ∈ D.rows) ∧
    (∀ (y : Space H) (x : Space G) (a : Fˣ), D.image (a ^ 2 • y) (a ^ 2 • x) ↔ D.image y x) ∧
    (KernelRows.Homogeneous D ↔ ∀ y ∈ C.Rows, ∀ x, C.Diagram y x → ∀ a : Fˣ,
      D.Δ (a ^ 2 • y) (a ^ 2 • x) / D.Δ y x = 1)

end Langlands.Endoscopy.Tempered
