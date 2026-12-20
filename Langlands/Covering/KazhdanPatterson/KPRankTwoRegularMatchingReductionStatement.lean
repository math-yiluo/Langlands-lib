import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularMatchingStatement
import Langlands.Covering.KazhdanPatterson.KPLinearResidualLocal
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentStatement

namespace Langlands.KazhdanPatterson

/-- Regular matching and local residual commutativity suffice for the
rank-two discrete moment comparison. -/
def KPRankTwoRegularMatchingReductionStatement : Prop :=
  KPRankTwoLocalResidualStatement → KPRankTwoRegularMatchingStatement →
    KPRankTwoDiscreteMomentStatement

end Langlands.KazhdanPatterson
