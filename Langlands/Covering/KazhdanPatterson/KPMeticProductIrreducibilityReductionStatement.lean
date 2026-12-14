import Langlands.Covering.KazhdanPatterson.KPMeticProductIrreducibilityStatement
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentStatement

namespace Langlands.KazhdanPatterson

/-- Comparison of metic products reduced to the local correspondence and its
segment-head and cuspidal twisting properties. -/
def KPMeticProductIrreducibilityReductionStatement : Prop :=
  KPMetaplecticCorrespondenceStatement → KPSegmentHeadCorrespondenceStatement →
  KPCuspidalLiftExponentStatement → KPMeticProductIrreducibilityStatement

end Langlands.KazhdanPatterson
