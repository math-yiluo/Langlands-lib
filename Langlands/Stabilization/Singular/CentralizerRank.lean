import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctor

/-! # Maximal tori in a connected reductive point centralizer -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open CategoryTheory.MonoidalCategory GroupScheme.AlgebraicFundamentalGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A connected reductive point centralizer contains the point in every maximal torus,
which is maximal in the ambient group. Its map on fundamental groups is surjective. -/
def CentralizerRankStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    (I G : GroupScheme (Spec (CommRingCat.of k))) (hI : IsConnectedReductive I)
    (hG : IsConnectedReductive G) (x : 𝟙_ _ ⟶ G.X) (i : I ⟶ G),
    (G.pointCentralizer x).IsRepresentedBy i →
    IsClosedSubgroup i ∧
    (∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (j : T.toGrp ⟶ I),
      IsMaximalTorus j →
      (∃ t : 𝟙_ _ ⟶ T.X, t ≫ (j ≫ i).hom.hom = x) ∧ IsMaximalTorus (j ≫ i)) ∧
    Function.Surjective (fundamentalGroupMap k E I G hI hG i)

end Langlands.Stabilization.Singular
