import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalMatchingReductionProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalTransferProof
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPWeylTorusPowerIntegralProof

namespace Langlands.KazhdanPatterson

/-- The linear matches of covering tests can be chosen with one common nonzero trace scale. -/
theorem kpRankTwoLocalMatching : KPRankTwoLocalMatchingStatement :=
  kpRankTwoLocalMatchingReduction kpRankTwoOrbitalTransfer kpGoodRegularSupport
    kpWeylTorusPowerIntegral

end Langlands.KazhdanPatterson
