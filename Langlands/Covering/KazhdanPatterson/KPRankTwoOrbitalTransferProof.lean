import Langlands.Covering.KazhdanPatterson.KPRankTwoOrbitalPatching
import Langlands.Covering.KazhdanPatterson.KPRankTwoAffineTransferProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitTransferProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitTransferProof

namespace Langlands.KazhdanPatterson

/-- Geometric orbital transfer from the even cover to the linear group in rank two. -/
theorem kpRankTwoOrbitalTransfer : KPRankTwoOrbitalTransferStatement :=
  kpRankTwoOrbitalPatching kpRankTwoAffineTransfer kpRankTwoSplitTransfer
    kpRankTwoNonsplitTransfer

end Langlands.KazhdanPatterson
