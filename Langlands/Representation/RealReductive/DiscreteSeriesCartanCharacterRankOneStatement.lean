import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# Characters of discrete series on a compact Cartan subgroup in split rank at most one

The restriction of `DiscreteSeriesCartanCharacterStatement` to the linear real reductive groups
`R` with `R.HasSplitRankAtMostOne`: every θ-stable Cartan subalgebra has split rank at most one,
the central split Lie algebra being removed as in `RealReductiveGroup.splitRank`.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Characters of discrete series and of their limits on a compact Cartan subgroup, in split
rank at most one**: `DiscreteSeriesCartanCharacterStatement R`, at the same universes, for a
group `R` all of whose θ-stable Cartan subalgebras have split rank at most one
(`HasSplitRankAtMostOne`). The connected formulas are those of Harish-Chandra 1966, §41,
Theorem 16, printed p. 96 (connected semisimple groups) and Knapp 1986, Theorem 12.7, printed
p. 436, and §XII.7, Theorem 12.26 and its proof, printed pp. 460–467; Knapp 1986, §XII.8, printed
pp. 467–472, treats the groups `M` of parabolics with finitely many components. -/
def DiscreteSeriesCartanCharacterRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → DiscreteSeriesCartanCharacterStatement.{u, v, w} R

end Langlands.RealReductive
