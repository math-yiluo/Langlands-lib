import Langlands.Endoscopy.Weighted.FacetSplitSubsystem
import Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap
import Langlands.GroupScheme.Lie.DynamicPointCount

/-! # The rank bound of split charts

The geometric split rank of the group of a split chart is the dimension of the
torus of its pinning, which is the rank of the character lattice of that torus;
the Levi coordinates of the chart identify that lattice with `D.X`. -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

local instance splitModelAffineBaseChange {k : Type r} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom (Functor.obj (GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k)))
      G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k (AlgebraicClosure k)))
  infer_instance

/-- The geometric split rank of the group of a split chart equals the rank of
the character lattice; in particular it is at most that rank. -/
theorem splitChartRank : SplitChartRankStatement.{i,x,y,r} := by
  intro D R k _ S
  let q := S.p.toSplitPinning
  have := q.isSplitTorus.isAffineHom
  rw [splitRank_eq_torusDimension_of_split_maximalTorus q.inclusion q.isSplitTorus
    q.isMaximalTorus q.isConnectedReductive,
    ← q.isSplitTorus.finrank_characterLattice_eq_lieDimension, ← S.L.weight.finrank_eq]

end Langlands.Endoscopy.Weighted.Facet
