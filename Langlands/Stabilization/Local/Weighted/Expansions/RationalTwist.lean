import Langlands.Stabilization.Local.Weighted.Expansions.InnerOrbit
import Langlands.Stabilization.Local.Weighted.Expansions.Untwisting
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # The rational twist extension attached to the untwisting fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open Endoscopy QuotientIntegration MeasureTheory Topology
open scoped _root_.CategoryTheory.MonObj PadicField.CanonicalLocalField

universe u

set_option maxHeartbeats 3000000 in
/-- In the rational base-point chart of III.2.3 the point groups give the
extension used in III.2.4, with finite cyclic central quotient and a twist
that fixes the centre pointwise. -/
def RationalTwistStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {G A H D : GroupScheme (Spec (CommRingCat.of F.Carrier))}
    (m : G ⟶ A) (hm : IsAdjointQuotient m) (i : G ⟶ H) (q : H ⟶ D)
    (j : G.X ⟶ H.X), IsQuasiSplit H → ∀ hd : IsTorus D, IsClosedSubgroup i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    let S := CommRingCat.of F.Carrier
    let L := CommAlgCat.of S F.Carrier
    let R := (algSpec S).obj (.op L)
    letI : TopologicalSpace L := F.canonicalTopologicalData.topology
    letI := G.affinePointsTopologicalSpace L
    letI := H.affinePointsTopologicalSpace L
    letI := D.affinePointsTopologicalSpace L
    letI : IsCommMonObj D.X := hd.isCommMonObj
    ∀ (a : R ⟶ A.X) (d : R ⟶ D.X) (hR : IsTerminal R),
    IsPullback j (hR.from G.X) q.hom.hom d →
    (∀ (T : Over (Spec S)) (g x y : T ⟶ G.X),
      (g * x * hm.innerAction.act (hR.from T ≫ a) y) ≫ j =
        (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) →
    (∀ u : R ⟶ D.X, ∃ (z : R ⟶ H.X) (n : ℤ),
      z ∈ (GroupScheme.center H).carrier R ∧ u = (z ≫ q.hom.hom) * d ^ n) →
    let θ := hm.innerAction.pointAut R a
    (GroupScheme.center H).carrier R = Subgroup.center (H.affinePoints L) ∧
    (∀ g ∈ Subgroup.center (G.affinePoints L), θ g = g) ∧
    ∃ B : TwistExtension θ (H.affinePoints L) (D.affinePoints L),
      B.i = G.affinePointsTarget i L ∧ B.q = H.affinePointsTarget q L ∧
      (∀ g, B.j g = g ≫ j) ∧ B.q B.t = d ∧ B.Untwists ∧
      IsOpen ((Subgroup.center (H.affinePoints L)).map B.q : Set (D.affinePoints L)) ∧
      Finite (D.affinePoints L ⧸ (Subgroup.center (H.affinePoints L)).map B.q)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RationalTwistStatement
