# The Weyl coefficient in the unitary block identity limit

`unitaryBlockDefiniteTraceMass` is the product of the trace volumes of
the compact unitary eigenvalue blocks. In the definite signature all
coordinates of each block are positive. The corresponding signature
Haar measure is the definite trace Haar measure in that rank.
`measureReal_unitaryBlockDefinite_univ` applies the trace-scale comparison
and the product measure formula to compute the total mass at scale \(c\)
as \(c\) times `unitaryBlockDefiniteTraceMass`.

The theorem `unitaryBlockTraceCollisionMass_eq_weyl` evaluates the
product of the singleton identity coefficients. Apply
`unitaryLiePositiveChamberTraceMass_eq_weyl` to each factor. The exponents
of the sign add and the ratios of the Weyl group orders multiply.
`unitaryBlockCollisionDerivative_eq_prod_singleton` applied to the
product of the linear Vandermondes identifies the product of the
singleton denominator pairings with the full block pairing. The
remaining factor is the definite trace mass.
