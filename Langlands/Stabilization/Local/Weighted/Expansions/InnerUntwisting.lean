import Langlands.Stabilization.Local.Weighted.Expansions.TwistingFibre
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.LocalField.PadicBridge

/-! # Untwisting a quasi-split inner twist over a p-adic field -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 2000000 in
/-- MW III.2.3 (i)–(viii) in the left chart of a rational base point.
The action on the right is given by the rational adjoint element `a`. -/
def InnerUntwistingStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {G A : GroupScheme (Spec (CommRingCat.of F.Carrier))}
    (m : G ⟶ A) (hm : IsAdjointQuotient m), IsQuasiSplit G →
    let S := CommRingCat.of F.Carrier
    let R := (algSpec S).obj (.op (CommAlgCat.of S F.Carrier))
    ∀ a : R ⟶ A.X,
      ∃ (H D : GroupScheme (Spec S)) (i : G ⟶ H) (q : H ⟶ D)
        (d : R ⟶ D.X) (j : G.X ⟶ H.X) (hR : IsTerminal R),
        IsQuasiSplit H ∧ IsTorus D ∧ IsClosedSubgroup i ∧
        (SubgroupFunctor.range i).IsNormal ∧
        RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q ∧
        IsPullback j (hR.from G.X) q.hom.hom d ∧
        (∀ (T : Over (Spec S)) (g x y : T ⟶ G.X),
          (g * x * hm.innerAction.act (hR.from T ≫ a) y) ≫ j =
            (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) ∧
        (∀ u : R ⟶ D.X, ∃ h : R ⟶ H.X, h ≫ q.hom.hom = u) ∧
        ∀ u : R ⟶ D.X, ∃ (z : R ⟶ H.X) (n : ℤ),
          z ∈ (GroupScheme.center H).carrier R ∧ u = (z ≫ q.hom.hom) * d ^ n

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InnerUntwistingStatement
