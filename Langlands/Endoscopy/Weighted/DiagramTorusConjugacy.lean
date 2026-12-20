import Langlands.Endoscopy.Weighted.DiagramToralTransport

/-! # Geometric comparison of the tori of two twisted centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

/-- Conjugation carrying the geometric points of one closed connected
reductive subgroup onto the other induces an isomorphism of groups.
Adjusting by the source subgroup aligns the prescribed maximal tori. -/
def DiagramTorusConjugacyStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {M D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    (g n : DiagramPinned F K) (h : D ⟶ M) (f : n.group ⟶ M),
    IsConnectedReductive D → IsClosedSubgroup h → IsClosedSubgroup f →
    let A := CommAlgCat.of F K
    let N := (D.affinePointsTarget h A).range
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    ∀ y : M.affinePoints A,
      (n.group.affinePointsTarget f A).range = N.map (MulAut.conj y).toMonoidHom →
      (∃! q : baseChanged F K D ≅ baseChanged F K n.group,
        q.hom ≫ B.map f = B.map h ≫
          ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm y)).hom) ∧
      ∀ j : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K D,
        IsMaximalTorus j →
        ∃ e : g.datum.Y ≃ₗ[ℤ] n.datum.Y,
          IsDiagramTorusTransport g n (M := M) (j ≫ B.map h) f e N y

end Langlands.Endoscopy.Weighted
