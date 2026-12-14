import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationProof
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform

namespace Langlands.KazhdanPatterson

/-- At fixed central character, two genuine representations lifting to the same
linear representation are isomorphic (Zou, Remark 3.2). -/
theorem kpCoverLiftUniqueness : KPCoverLiftUniquenessStatement :=
  kpCoverLiftUniqueness_of_starCharacterDetermination kpStarCharacterDetermination

end Langlands.KazhdanPatterson
