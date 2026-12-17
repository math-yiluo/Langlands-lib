import Langlands.GroupScheme.AlgebraicFundamentalGroup
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The centralizer of the preimage torus in the simply connected cover -/

namespace Langlands.GroupScheme.AlgebraicFundamentalGroup

open _root_.CategoryTheory _root_.AlgebraicGeometry

universe u

/-- Let `G` be connected reductive over a field `k`, and let `a` be a choice of maximal torus
`T`, derived subgroup and simply connected derived cover `G_sc → G`, with inverse image torus
`U` of `T` in `G_sc`. Then the centralizer in `G` of the image of `U` is `T`: the all-test
centralizer `torusCentralizer` of the composite `U → G_sc → G` equals the subgroup functor of
points of `T`. -/
def PreimageTorusCentralizerStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k))),
    IsConnectedReductive G → ∀ a : Choice k G,
      torusCentralizer (T := a.scTorus) (a.scInclusion ≫ a.covering ≫ a.derivedInclusion) =
        SubgroupFunctor.range a.inclusion

end Langlands.GroupScheme.AlgebraicFundamentalGroup
