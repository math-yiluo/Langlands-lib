import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestriction
import Langlands.Endoscopy.Weighted.DiagramToralTransport

/-! # The geometric comparison on the smaller Levi with the forward Weyl action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

/-- Restriction and the Weyl change of the diagram produce a transporter
for the smaller Levi with the same representative `y` and subgroup `N`. -/
def DiagramForwardRestrictedTransportStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramForwardEllipticFace I r}
    (T : DiagramForwardRestrictedShift D E s)
    (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M) (f : n.group ⟶ M)
    (N : Subgroup (M.affinePoints (CommAlgCat.of F K))) (y : M.affinePoints (CommAlgCat.of F K)),
    (n.group.affinePointsTarget f (CommAlgCat.of F K)).range =
      N.map (MulAut.conj y).toMonoidHom →
    IsDiagramTorusTransport g n (M := M) i f D.inner N y →
    IsDiagramTorusTransport g s (M := M) i (T.face.incl ≫ f) T.small.inner N y


end Langlands.Endoscopy.Weighted
