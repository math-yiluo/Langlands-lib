# Regular occurrence from a signed Cartan numerator

The proof of `CartanConnectedRegularOccurrenceReductionStatement` starts with
the restriction of the given differential to the Cartan in \(^{0}\mathfrak g\).
`exists_dominant_zeroCartan_of_isRhoCoverDifferential` supplies a dominant
positive system and the analytically integral shifted form. Restriction
preserves regularity, so the assumed parametrization produces a discrete
series of that parameter for the Haar measure pulled back to
\(^{0}(^{0}G)\).

Extend this representation by the trivial character of \(A_G\).
The restriction of the extension to \(^{0}G\) recovers the original action
on the same Hilbert space. `CompactCentreTemperedProof` transfers the
discrete-series condition. `CompactCentreTraceTransferProof` and the
isomorphism \(^{0}(^{0}G)\simeq{}^{0}G\) transfer the continuity on regular
elements, the integrability of the products with test functions and the
trace identity.

The assumed signed numerator formula gives a genuine seed with the same
restricted differential as the prescribed character. By exponential
generation of the Cartan subgroup and
`eq_rhoCoverCharacter_of_isRhoCoverDifferential`, the two characters agree.
Both sign factors in the formula are powers of \(-1\). The coefficient
lemma in `CartanOccurrenceCoefficient` groups the terms of the finite
Weyl sum and gives the nonzero coefficient at this seed.
