import Langlands.Covering.KazhdanPatterson.KPCuspidalSpectralComparisonStatement

namespace Langlands.KazhdanPatterson

/-- Separation and exhaustion reduce the lifted trace identity to the spectral comparison. -/
def KPCuspidalSpectralReductionStatement : Prop :=
  KPCuspidalSpectralComparisonStatement → KPCuspidalLiftedTraceIdentityStatement

end Langlands.KazhdanPatterson
