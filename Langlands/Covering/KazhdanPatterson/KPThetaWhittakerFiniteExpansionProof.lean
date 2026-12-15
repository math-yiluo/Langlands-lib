import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerExpansionReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerPlaceSetExpansionProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSeparationProof

/-!
# Proof of the finite expansion of the Whittaker coefficients of the exceptional residues

`kpThetaWhittakerExpansion` proves `KPThetaWhittakerExpansionStatement` (Kazhdan–Patterson,
*Metaplectic forms*, Theorem II.2.2, the finite expansion on p. 119) by applying the reduction
`kpThetaWhittakerExpansionStatement_of` to the proofs of its three hypotheses.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

/-- **Kazhdan–Patterson, Theorem II.2.2 (finite expansion).** -/
theorem kpThetaWhittakerExpansion : KPThetaWhittakerExpansionStatement :=
  kpThetaWhittakerExpansionStatement_of kpEisensteinWhittakerPlaceSetExpansion
    kpPlaceSetWhittakerSeparation kpPlaceSetWhittakerHolomorphyStatement

end Langlands.KazhdanPatterson
