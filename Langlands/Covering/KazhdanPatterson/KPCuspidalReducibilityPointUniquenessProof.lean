import Langlands.Covering.KazhdanPatterson.KPPositiveReducibilityPointComparison
import Langlands.Covering.KazhdanPatterson.KPIntegerRatioIrreducibility

/-! # Uniqueness of a positive reducibility point on a Kazhdan–Patterson cuspidal line -/

namespace Langlands.KazhdanPatterson

universe u

/-- **Uniqueness of a positive reducibility point** (Kaplan, Lapid and Zou, §7.1, after
Proposition 7.2, following Lapid and Mínguez, Appendix A, Lemma A.3). For an irreducible
quasicuspidal genuine representation `ρ` of a Kazhdan–Patterson cover there is at most one `s > 0`
for which some metaplectic tensor product of `(ρ, ρ ν ^ s)` has reducible normalized induction. -/
theorem kpCuspidalReducibilityPointUniqueness :
    KPCuspidalReducibilityPointUniquenessStatement.{u} :=
  kpCuspidalReducibilityPointUniqueness_of_integerRatio kpIntegerRatioIrreducibility

end Langlands.KazhdanPatterson
