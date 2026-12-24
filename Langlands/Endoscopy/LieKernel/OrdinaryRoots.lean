import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Root compatibility for an ordinary endoscopic context -/

namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

/-- The pinned cocharacter isomorphism carries each coroot to a coroot of `S`,
and the root of `S` at that same index pulls back to the corresponding root of `H`. -/
def OrdinaryContext.CarriesRoots {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H) : Prop :=
  ∀ i : C.pinH.toSplitPinning.rootIndex, ∃ j : C.pinS.toSplitPinning.rootIndex,
    C.ell (C.pinH.toSplitPinning.rootDatum.coroot i) = C.pinS.toSplitPinning.rootDatum.coroot j ∧
    ∀ y, C.pinH.toSplitPinning.rootDatum.toLinearMap (C.pinH.toSplitPinning.rootDatum.root i) y =
      C.pinS.toSplitPinning.rootDatum.toLinearMap (C.pinS.toSplitPinning.rootDatum.root j) (C.ell y)

end Langlands.Endoscopy.LieTrace
