import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalTransfer
import Langlands.Covering.KazhdanPatterson.KPWeylTorusPowerIntegral
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportStatement

namespace Langlands.KazhdanPatterson

/-- Deduce the local trace comparison from geometric transfer, support of regular
characters, and the change of variables on rational tori. -/
def KPRankTwoLocalMatchingReductionStatement : Prop :=
  KPRankTwoOrbitalTransferStatement → KPGoodRegularSupportStatement →
    KPWeylTorusPowerIntegralStatement → KPRankTwoLocalMatchingStatement

end Langlands.KazhdanPatterson
