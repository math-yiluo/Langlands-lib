import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Finite orbit presentations for ordinary image fibres -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- Both image fibres have finite rational transversals. With the root
compatibility for rows without images this yields all of `OrdinaryFinite`. -/
def OrdinaryFibresStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) (D : OrdinaryData G H), OrdinaryGeometry C D →
    (∀ y, Nonempty (Orbits G {x | D.image y x})) ∧
    (∀ x, Nonempty (Orbits H {y | D.image y x})) ∧
    (C.CarriesRoots → OrdinaryFinite K D)

end Langlands.Endoscopy.Generic
