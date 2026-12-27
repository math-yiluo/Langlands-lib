import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary
import Langlands.GroupScheme.SubgroupPreimageQuotient

/-! # Geometric conjugacy in an untwisting fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open Endoscopy.SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 2000000 in
/-- Geometric conjugacy on the fibre is the restriction of geometric
conjugacy in the ambient group, with no additional rational points in
the ambient geometric class. -/
def StableFibreStatement : Prop :=
  ∀ {k : Type u} [Field k] {G H D : GroupScheme (Spec (CommRingCat.of k))}
    {R : Over (Spec (CommRingCat.of k))} (hR : IsTerminal R)
    (θ : G ≅ G) (i : G ⟶ H) (q : H ⟶ D) (d : R ⟶ D.X) (j : G.X ⟶ H.X),
    IsConnectedReductive H → IsTorus D →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    IsPullback j (hR.from G.X) q.hom.hom d →
    (∀ (T : Over (Spec (CommRingCat.of k))) (g x y : T ⟶ G.X),
      (g * x * (y ≫ θ.hom.hom.hom)) ≫ j =
        (g ≫ i.hom.hom) * (x ≫ j) * (y ≫ i.hom.hom)) →
    ∀ (x : rationalPoints G) (h : rationalPoints H),
      geometricConjugate (Iso.refl H) (x ≫ j) h ↔
        ∃! y : rationalPoints G, y ≫ j = h ∧ geometricConjugate θ x y

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.StableFibreStatement
