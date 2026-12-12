import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportStatement
import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationStatement

/-! # Reduction of star character determination to regular support and local integrability -/

namespace Langlands.KazhdanPatterson

/-- The good regular support condition and the local character theorem suffice to
separate genuine representations with common central character by star values. -/
def KPStarCharacterDeterminationReductionStatement : Prop :=
  KPGoodRegularSupportStatement → KPCharacterLocalIntegrabilityStatement →
    KPStarCharacterDeterminationStatement

end Langlands.KazhdanPatterson
