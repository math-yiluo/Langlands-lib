import Langlands.Representation.RealReductive.NormalizedInductionNontrivialRankOneStatement
import Langlands.Representation.RealReductive.NormalizedInductionNontrivialProof

/-! # Proof of `NormalizedInductionNontrivialRankOneStatement` -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Induced representations of nonzero representations are nonzero, split rank at most one**:
the proof of `NormalizedInductionNontrivialRankOneStatement R`. The hypothesis
`R.HasSplitRankAtMostOne` is not used: the conclusion is `normalizedInductionNontrivial R`. -/
theorem normalizedInductionNontrivialRankOne (R : RealReductiveGroup 𝔸 G) :
    NormalizedInductionNontrivialRankOneStatement.{u, v, w} R :=
  fun _ => normalizedInductionNontrivial R

end Langlands.RealReductive
