import Langlands.GroupScheme.SubgroupPreimageQuotient
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Geometry of the fibre product in MW III.2.3 -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme

universe u

/-- Base change of the preliminary extension along the geometrically
split torus map of III.2.2 preserves quasi-splitness and exactness. -/
def UntwistingGeometryStatement : Prop :=
  ∀ {k : Type u} [Field k] {G H D P : GroupScheme (Spec (CommRingCat.of k))}
    (i : G ⟶ H) (q : H ⟶ D) (f : P ⟶ D),
    IsQuasiSplit H → IsTorus D → IsTorus P → IsTorus (GroupScheme.kernel f) →
    IsClosedSubgroup i → RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    let B := GroupScheme.baseChange (toAlgebraicClosure k)
    (∃ r : B.obj D ⟶ B.obj P, r ≫ B.map f = 𝟙 _) →
    let W := SubgroupPreimage.groupScheme q f
    let a := SubgroupPreimage.inclusion q f
    let b := SubgroupPreimage.projection q f
    IsQuasiSplit W ∧ IsTorus (GroupScheme.kernel a) ∧ IsCentral (kernelι a) ∧
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernelι a)) a ∧
    ∃ j : G ⟶ W, j ≫ a = i ∧ IsClosedSubgroup j ∧ (SubgroupFunctor.range j).IsNormal ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) b

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.UntwistingGeometryStatement
