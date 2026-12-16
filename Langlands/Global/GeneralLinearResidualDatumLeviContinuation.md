# Meromorphic continuation of the compactly averaged Levi coefficients

Fix a datum Gram contour `C`, a section `φ` and a Weyl index `i`.
`C.leviAverage φ i` pairs the intertwining integral at a complex character
parameter with the original section on the norm-one Levi quotient, averages
over the standard compact subgroup, and multiplies by the contour scale.
`C.HasLeviContinuation φ i H` requires meromorphy in linear coordinates on
a domain containing the imaginary subspace, a uniform bound there on that
subspace, and pointwise agreement with the average throughout a sufficiently
regular chamber.

`exists_leviContinuation` derives such an `H` for a cuspidal datum section
whose inducing realizations are trivial on the split centres, assuming
compactness of the additive adelic quotient. The derivation uses
`MainTermFamily.intertwiningSquareIntegrableExpansion` applied to the
square-integrable induced form attached to the section. Pair each term with
the section on the product of the compact subgroup and the norm-one quotient.
The two restrictions lie in $L^2$, so their product is integrable and each
pairing supplies a constant. The resulting finite linear combination of
meromorphic scalar coefficients is meromorphic by
`MainTermOrigin.isMeromorphicInCoordinatesOn_sum_mul_const`.
`exists_imaginaryExpansion_pairing_bound` gives the bound before scaling.
Fubini and the pointwise expansion in the regular chamber give the original
iterated integral there.

`HasLeviContinuation.exists_initialPlane_eq` then identifies the continuation
with `C.initialPlaneCoefficient` in singleton plane coordinates. The formula
for `C.point` separates the real and imaginary parts and the latter leaves
regularity unchanged. The bound above concerns purely imaginary parameters.
A bound along a strip crossing poles would require further estimates.
