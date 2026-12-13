import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceExpansion

namespace Langlands.KazhdanPatterson

/-- Isolate the linear cusp in the moment expansion and pass from anti-genuine
matching tests to all matching pairs. -/
def KPRankTwoTraceIsolationStatement : Prop :=
  KPRankTwoTraceExpansionStatement → KPRankTwoMatchingComparisonStatement

end Langlands.KazhdanPatterson
