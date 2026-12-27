import Langlands.GroupScheme.Adjoint.InnerAction
import Langlands.GroupScheme.SubgroupPreimageQuotient

/-! # A scheme chart for the twisting fibre in MW III.2.3 -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

/-- In the chart of a chosen base point with inner action by the adjoint
element `a`, the translated kernel is the twisting fibre as a scheme. -/
def TwistingFibreStatement : Prop :=
  ∀ {k : Type u} [Field k] {G A H D : GroupScheme (Spec (CommRingCat.of k))}
    {R : Over (Spec (CommRingCat.of k))} (hR : IsTerminal R)
    (m : G ⟶ A) (hm : IsAdjointQuotient m) (i : G ⟶ H) (q : H ⟶ D) (π : H ⟶ A),
    IsClosedSubgroup i → RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    IsCentral (kernelι π) → i ≫ π = m →
    ∀ (a : R ⟶ A.X) (t : R ⟶ H.X), t ≫ π.hom.hom = a →
    ∃ j : G.X ⟶ H.X,
      IsPullback j (hR.from G.X) q.hom.hom (t ≫ q.hom.hom) ∧
      ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ G.X),
        x ≫ j = (x ≫ i.hom.hom) * (hR.from T ≫ t) ∧
        ∀ g y : T ⟶ G.X,
          (g * x * hm.innerAction.act (hR.from T ≫ a) y) ≫ j =
            (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TwistingFibreStatement
