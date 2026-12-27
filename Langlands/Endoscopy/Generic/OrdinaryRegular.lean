import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Regularity and finite stable classes in the ordinary comparison -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- The regularity assumptions in the ordinary comparison follow from
root compatibility, even on the rows with no rational image. Only the
forward and reverse image fibres remain to check for finiteness. -/
def OrdinaryRegularStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H),
    C.CarriesRoots → OrdinaryGeometry C D →
    (∀ y x, D.image y x → Regular G x ∧ Regular H y) ∧
    (∀ y ∈ D.rows, ∀ v ∈ stable H K y, v ∈ D.rows ∧ Regular H v) ∧
    (OrdinaryFinite K D ↔
      (∀ y ∈ D.rows, Nonempty (Orbits G {x | D.image y x})) ∧
      ∀ x, Regular G x → Nonempty (Orbits H {y | D.image y x}))

end Langlands.Endoscopy.Generic
