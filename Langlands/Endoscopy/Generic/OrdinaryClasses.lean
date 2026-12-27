import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Geometric classes in ordinary Lie algebra diagrams -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace LocalDuality
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

/-- The given pinned tangent vector represents the rational element after
geometric conjugation. -/
def OnPin {F K : Type u} [Field F] [Field K] [Algebra F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (d : GaloisPinningData F K H) (y : Space H) (v : lieKernel d.toSplitPinning.torus.toGrp K) : Prop :=
  ∃ h : GeometricLie.Points K H, adjoint H K h (GeometricLie.extend K H y).val =
    Additive.ofMul (Lie.kernelBaseChangeEquiv F K H K (Lie.targetMap d.toSplitPinning.inclusion K v))

/-- The inner leg preserves and reflects stable equivalence. On the
admissible leg a pinned torus identification induces the prescribed
cocharacter map and carries one representing tangent to the other. -/
def OrdinaryClassesStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H),
    (∀ {y x y' x'} (d : C.Diagram y x) (e : C.Diagram y' x'),
      x' ∈ stable G K x ↔ e.z ∈ stable S K d.z) ∧
    ∀ {y z}, C.ImageAt y z →
      ∃ (a : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus)
        (t : lieKernel C.pinH.toSplitPinning.torus.toGrp K),
        (∀ ν : cocharacterLattice C.pinH.toSplitPinning.torus, ν ≫ a.hom = C.ell ν) ∧
        OnPin C.pinH y t ∧ OnPin C.pinS z (Lie.targetMap (CommGroupScheme.groupHom a.hom) K t)

end Langlands.Endoscopy.Generic
