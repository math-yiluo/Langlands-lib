import Langlands.Endoscopy.Weighted.DiagramShiftRestriction
import Langlands.Endoscopy.Weighted.DiagramToralTransport
import Langlands.GroupScheme.Reductive.GaloisPinningTransport

/-! # Transporting a shifted Lie parameter along a rational isomorphism -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

/-- Retain the original torus and its character and cocharacter lattices
while moving its inclusion by a rational group isomorphism. -/
def DiagramPinned.moved {F K : Type} [Field F] [Field K] [Algebra F K]
    (n : DiagramPinned F K) {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (q : n.group ≅ H) : DiagramPinned F K where
  group := H
  pin := n.pin.transport q

/-- The shift moves with the centralizer. If the isomorphism is induced
by a corrected transporter, the moved cocharacter identification realizes
the torus transport for the original representative. -/
def DiagramShiftTransportStatement : Prop :=
  ∀ {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} (D : DiagramShiftData I n)
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] (q : n.group ≅ H),
    let n' := n.moved q
    let t := Lie.targetMapLinear q.hom F
    ∃ D' : DiagramShiftData I n',
      D'.f = D.f ≫ q.hom ∧ (∀ y, D'.inner y = D.inner y) ∧
      (D.Based → D'.Based) ∧ (n.RationalChamber → n'.RationalChamber) ∧
      (∀ Zbar Z, D'.Transports Zbar (t Z) ↔ D.Transports Zbar Z) ∧
      (∀ Z X, D'.shift (t Z) X = t (D.shift Z X)) ∧
      ∀ {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
        (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F K M)
        (u : n.group ⟶ M) (v : H ⟶ M) (c : M ≅ M), q.hom ≫ v = u ≫ c.hom →
        let A := CommAlgCat.of F K
        let N := (n.group.affinePointsTarget u A).range
        IsDiagramTorusTransport g n (M := M) i u D.inner N 1 →
        ∀ (y : M.affinePoints A), ∀ d ∈ N,
          M.affinePointsTarget c.hom A = (MulAut.conj (y * d)).toMonoidHom →
          IsDiagramTorusTransport g n' (M := M) i v D'.inner N y ∧
          (H.affinePointsTarget v A).range = N.map (MulAut.conj y).toMonoidHom

end Langlands.Endoscopy.Weighted
