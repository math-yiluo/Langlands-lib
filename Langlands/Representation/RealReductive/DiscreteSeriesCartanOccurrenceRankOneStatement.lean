import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-! # Occurrence of genuine compact Cartan characters in split rank at most one -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The restriction of `DiscreteSeriesCartanOccurrenceStatement` to groups whose θ-stable
Cartan subalgebras have split rank at most one. -/
def DiscreteSeriesCartanOccurrenceRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → DiscreteSeriesCartanOccurrenceStatement.{u, v, w} R

end Langlands.RealReductive
