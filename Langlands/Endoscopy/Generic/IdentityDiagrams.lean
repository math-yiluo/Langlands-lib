import Langlands.Endoscopy.Generic.IdentityComparison
import Langlands.Endoscopy.LieKernel.OrdinaryRoots

/-! # Regular diagrams for the identity endoscopic datum -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
universe u

/-- With identical pinnings, the identity cocharacter map and the identity
twist, the regular diagram relation is stable conjugacy. -/
def IdentityDiagramsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K H H H), C.pinH = C.pinS →
    HEq C.ell (AddEquiv.refl (cocharacterLattice C.pinH.toSplitPinning.torus)) →
    C.twist = MulEquiv.refl _ →
    C.CarriesRoots ∧ (∀ x, Regular H x → Nonempty (C.ImageAt x x)) ∧ IdentityIncidence C

end Langlands.Endoscopy.Generic
