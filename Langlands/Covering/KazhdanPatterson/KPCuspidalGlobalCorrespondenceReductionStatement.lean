import Langlands.Covering.KazhdanPatterson.KPMeticLocalComponentLiftStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftedTraceIdentityStatement

namespace Langlands.KazhdanPatterson

/-- The finite-place cuspidal correspondence follows from local existence and the
lifted trace identity with exhaustion of the discrete spectrum. -/
def KPCuspidalGlobalCorrespondenceReductionStatement : Prop :=
  KPMeticLocalComponentLiftStatement → KPCuspidalLiftedTraceIdentityStatement →
    KPCuspidalGlobalCorrespondenceStatement

end Langlands.KazhdanPatterson

