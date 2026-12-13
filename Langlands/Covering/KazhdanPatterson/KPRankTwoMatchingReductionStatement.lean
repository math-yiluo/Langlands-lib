import Langlands.Covering.KazhdanPatterson.KPRankTwoMatchingComparison
import Langlands.Covering.KazhdanPatterson.KPRankTwoEvenSphericalComparison

namespace Langlands.KazhdanPatterson

/-- Pass from comparison on matching pairs with arbitrary complex weights
to the normalized signed spherical comparison for supplied lifts. -/
def KPRankTwoMatchingReductionStatement : Prop :=
  KPRankTwoLocalMatchingStatement → KPRankTwoMatchingComparisonStatement →
    KPRankTwoEvenSphericalComparisonStatement

end Langlands.KazhdanPatterson
