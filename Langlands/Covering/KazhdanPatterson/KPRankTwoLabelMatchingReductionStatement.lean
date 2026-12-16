import Langlands.Covering.KazhdanPatterson.KPRankTwoLabelMatchingStatement
import Langlands.Covering.KazhdanPatterson.KPLinearResidualLocal
import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentStatement

namespace Langlands.KazhdanPatterson

/-- Labelled matching and local residual commutativity suffice for the
rank-two discrete moment comparison. -/
def KPRankTwoLabelMatchingReductionStatement : Prop :=
  KPRankTwoLocalResidualStatement → KPRankTwoLabelMatchingStatement →
    KPRankTwoDiscreteMomentStatement

end Langlands.KazhdanPatterson
