import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.SplitRankOne

/-! # The induced character distribution in split rank at most one -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The induced character formula in distribution form for groups whose θ-stable Cartan
subalgebras have split rank at most one modulo the central split Lie algebra. The density,
test functions and trace are those of `InducedCharacterDistributionStatement`. -/
def InducedCharacterDistributionRankOneStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.HasSplitRankAtMostOne → InducedCharacterDistributionStatement.{u, v, w} R

end Langlands.RealReductive
