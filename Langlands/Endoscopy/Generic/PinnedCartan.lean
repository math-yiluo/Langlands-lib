import Langlands.Endoscopy.Generic.OrdinaryClasses

/-! # Pinned coordinates of a rational Cartan subspace -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

/-- Coordinates in one pinned torus simultaneously represent the entire
rational Cartan, and span the full toral Lie algebra over the closure. -/
def PinnedCartanStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsAlgClosed K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (d : GaloisPinningData F K H) (x : Space H), IsConnectedReductive H → Regular H x →
    letI : IsAffineHom d.toSplitPinning.torus.toGrp.X.hom := d.isSplitTorus.isAffineHom
    ∃ (g : GeometricLie.Points K H) (t : Cartan H x →ₛₗ[(Algebra.ofId F K).toRingHom]
        Additive (lieKernel d.toSplitPinning.torus.toGrp K)),
      (∀ v, adjoint H K g (GeometricLie.extend K H v.val).val = Additive.ofMul
        (Lie.kernelBaseChangeEquiv F K H K (Lie.targetMap d.toSplitPinning.inclusion K (t v).toMul))) ∧
      Submodule.span K (Set.range t) = ⊤

end Langlands.Endoscopy.Generic
