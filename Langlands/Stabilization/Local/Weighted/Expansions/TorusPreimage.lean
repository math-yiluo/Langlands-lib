import Langlands.GroupScheme.SubgroupPreimageKernel
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.AffinePoints

/-! # The final fibre product in the torus image lemma -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open CategoryTheory _root_.AlgebraicGeometry GroupScheme SubgroupPreimage
open scoped CategoryTheory.MonObj

universe u

/-- Pulling a geometrically split projection of tori back to a torus
preserves geometric splitting and the torus kernel, and the rational
image is the exact inverse image of the original rational image. -/
def TorusPreimageStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D T : GroupScheme (Spec (CommRingCat.of k))}
    (q : G ⟶ D) (i : T ⟶ D), IsTorus G → IsTorus T → IsTorus (GroupScheme.kernel q) →
    let b := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    let B := GroupScheme.baseChange b
    (∃ s : B.obj D ⟶ B.obj G, s ≫ B.map q = 𝟙 _) →
    let P := SubgroupPreimage.groupScheme q i
    let f := SubgroupPreimage.projection q i
    let R := CommAlgCat.of (CommRingCat.of k) k
    IsTorus P ∧ IsTorus (GroupScheme.kernel f) ∧
      ConnectedSpace (B.obj (GroupScheme.kernel f)).X.left ∧
      (∃ r : B.obj T ⟶ B.obj P, r ≫ B.map f = 𝟙 _) ∧
      ∀ t : T.affinePoints R, (∃ x : P.affinePoints R, x ≫ f.hom.hom = t) ↔
        ∃ g : G.affinePoints R, g ≫ q.hom.hom = t ≫ i.hom.hom

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TorusPreimageStatement
