# Matching tests for local character values

Let a regular elliptic element of the split group and a regular unit of the division
algebra correspond. For open neighbourhoods of the two elements, the lemma constructs
matching tests of integral one supported in the conjugacy saturation of the split
neighbourhood and in the division neighbourhood. It uses regular orbital transfer and
the Haar integral identity for regular-supported matching tests.

The regular coefficient slice realizes the points of a clopen neighbourhood of the
common coefficient vector inside the split neighbourhood. Every regular split element
with coefficients there is conjugate to a slice value. Equality of the monic
polynomials implies that every division unit in the corresponding coefficient preimage
is regular. A normalized compact open indicator in the intersection of that preimage
with the division neighbourhood supplies the division test. After transfer, the
common coefficient cutoff confines the split test to the desired conjugacy saturation
while preserving the orbital integrals on corresponding pairs.

The transferred split test has the same mass as the normalized division test by
`DivisionMatchingIntegralStatement`. The split window's character value continues to
evaluate tests supported in its conjugacy saturation by modular covariance.

For a finite family of division representations, intersect the character value windows
of all its members. The matching tests for this intersection and the split character's
window evaluate all the corresponding character values with the same two Haar measures.

This localization gives the passage from a matching trace identity to a regular
character identity: from the trace identity at the end of Deligne–Kazhdan–Vignéras,
§B.1.b (printed p. 79), to the pointwise product character equation at the opening of
§B.1.f (printed p. 81). The small matching tests near corresponding regular elements are
those of Badulescu, §5, proof of Proposition 5.8, printed p. 734. The common coefficient
cutoff of `DivisionCoefficientCutoff` implements this localization.
