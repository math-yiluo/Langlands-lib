import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# The discrete series of a regular parameter on a compact Cartan subgroup in split rank at most one

The restriction of part (a′) of `DiscreteSeriesCartanCharacterStatement`,
`DiscreteSeriesCartanParameterNumeratorStatement`, to the linear real reductive groups `R` with
`R.HasSplitRankAtMostOne`: every θ-stable Cartan subalgebra has split rank at most one, the
central split Lie algebra being removed as in `RealReductiveGroup.splitRank`.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Part (a′) of `DiscreteSeriesCartanCharacterStatement` in split rank at most one**:
`DiscreteSeriesCartanParameterNumeratorStatement R`, at the same universes, for a group `R` all
of whose θ-stable Cartan subalgebras have split rank at most one (`HasSplitRankAtMostOne`). The
formula is that of Harish-Chandra 1966, §41, Theorem 16, printed p. 96, and Knapp 1986,
Theorem 12.7, printed p. 436. -/
def DiscreteSeriesCartanParameterNumeratorRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → DiscreteSeriesCartanParameterNumeratorStatement.{u, v, w} R

end Langlands.RealReductive
