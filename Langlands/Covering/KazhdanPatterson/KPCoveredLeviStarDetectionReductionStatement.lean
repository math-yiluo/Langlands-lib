import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.KPCoveredLeviStarDetectionStatement

/-! # Reduction of covered Levi character detection to local integrability -/

namespace Langlands.KazhdanPatterson

/-- Local integrability and regular character values on the individual covers
suffice for detection on tuples of regular powers in a covered Levi. -/
def KPCoveredLeviStarDetectionReductionStatement : Prop :=
  KPCharacterLocalIntegrabilityStatement → KPCoveredLeviStarDetectionStatement

end Langlands.KazhdanPatterson
