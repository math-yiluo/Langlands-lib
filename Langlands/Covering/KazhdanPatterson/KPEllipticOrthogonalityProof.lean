import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.KPWindowCharacterBoundProof

/-! # Elliptic orthogonality for genuine square-integrable representations -/

namespace Langlands.KazhdanPatterson

/-- The normalized elliptic character pairing for the Kazhdan–Patterson cover. -/
theorem kpEllipticOrthogonality : KPEllipticOrthogonalityStatement :=
  kpEllipticOrthogonality_of_windowCharacterBound kpCharacterLocalIntegrability
    kpWindowCharacterBound

end Langlands.KazhdanPatterson
