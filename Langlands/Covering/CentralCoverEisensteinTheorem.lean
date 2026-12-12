import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Covering.CentralCoverIntertwiningMeromorphicContinuation
import Langlands.Covering.CentralCoverEisensteinRegularComparison
import Langlands.Covering.CentralCoverIntertwiningRootHyperplane
import Langlands.Covering.CentralCoverEisensteinRootHyperplane

namespace Langlands.Covering.CentralCover

universe u v

/-- Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), over number fields on finite
central coverings of adelic groups. -/
theorem coverEisensteinTheorem : CoverEisensteinTheoremStatement.{u, v} :=
  ⟨coverEisensteinMeromorphicContinuation, coverIntertwiningMeromorphicContinuation,
    coverEisensteinFunctionalEquation, coverIntertwiningRootHyperplane, coverEisensteinRootHyperplane⟩

end Langlands.Covering.CentralCover
