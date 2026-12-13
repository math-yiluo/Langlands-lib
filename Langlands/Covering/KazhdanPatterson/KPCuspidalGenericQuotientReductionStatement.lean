import Langlands.Covering.KazhdanPatterson.KPGenericMeticQuotientStatement
import Langlands.Covering.KazhdanPatterson.KPIrreducibleMeticLocalComponentLiftStatement
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftedTraceIdentityStatement

namespace Langlands.KazhdanPatterson

/-- The irreducible version of local lifting suffices if meticity passes to generic
quotients under the coprimality hypotheses of the correspondence. -/
def KPCuspidalGenericQuotientReductionStatement : Prop :=
  KPGenericMeticQuotientStatement → KPIrreducibleMeticLocalComponentLiftStatement →
    KPCuspidalLiftedTraceIdentityStatement → KPCuspidalGlobalCorrespondenceStatement

end Langlands.KazhdanPatterson
