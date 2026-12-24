import Langlands.Endoscopy.Weighted.FacetSplitSubsystem
import Langlands.Endoscopy.Weighted.FacetSplitWordModel
import Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap
import Langlands.GroupScheme.Lie.DynamicPointCount

/-! # The word model and the rank bound of split charts

The word model: the pinned root datum of a chart normalized by words is realized
by a split pinning of a connected reductive group over the residue field, and the
word vectors of that pinning give a rational split chart.

The rank bound: the geometric split rank of the group of a split chart is the
dimension of the torus of its pinning, which is the rank of the character lattice
of that torus; the Levi coordinates of the chart identify that lattice with
`D.X`. -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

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

/-- The word model: a chart normalized by words gives a rational split chart over
the residue field whose root vectors are the word vectors. -/
theorem splitWordModel : SplitWordModelStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w hC
  obtain ⟨M, -, -, hMw, -⟩ := hC
  have hw := SplitWordModel.chart_root_eq_reflectionWord hMw
  obtain ⟨b, -, hidx, -⟩ := hMw
  obtain ⟨G, _, q, L, b', hidx'⟩ := SplitWordModel.exists_splitPinning k M.L w b hidx
  exact SplitWordModel.exists_splitChart q L w b' hidx' hw

end Langlands.Endoscopy.Weighted.Facet
