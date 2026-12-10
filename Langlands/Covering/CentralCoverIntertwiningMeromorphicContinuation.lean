import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Covering.CentralCoverIntertwiningContinuationFromEisenstein
import Langlands.Covering.CentralCoverIntertwiningFiniteSpan

/-! Meromorphic continuation of global intertwining operators on finite central coverings. -/

universe u v

namespace Langlands.Covering.CentralCover

/-- Bernstein–Lapid, Theorem 2.3 (3), on finite central coverings over number fields. -/
theorem coverIntertwiningMeromorphicContinuation : CoverIntertwiningMeromorphicContinuationStatement.{u,v} :=
  (coverIntertwiningContinuationFromEisenstein coverEisensteinMeromorphicContinuation).2
    coverIntertwiningFiniteSpan

end Langlands.Covering.CentralCover
