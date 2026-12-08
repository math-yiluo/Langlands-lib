# Transfer of the unitary identity limit from Lie algebra to group

`HasUnitaryLieOrbitalIdentityLimit` gives the Lie-algebra inputs needed to
transfer the derivative limit at the identity. It pairs the limit in the
regular angle filter with bounds on all derivatives of strictly lower order.
The constant uses the linear Vandermonde reference derivative and the
specified compact-form volume. The central orbit is a point, so its
contribution is the mass of its quotient measure times the test value at zero.

`unitaryOrbitalDerivativeLimit_at_zero_of_unitaryLieOrbitalIdentityLimit`
uses the normalized group orbital integral as the function of angles. In
exponential coordinates its germ is the normalized orbital integral of one
compactly supported smooth matrix test times the smooth invariant
Vandermonde factor. The regular loci give the same filter at zero. On regular
angles close to zero the matrix-test integral after normalization is smooth
because it is the quotient of the smooth group normalization by the nonzero
factor.

The invariant multiplier estimate transfers the derivative limit. The factor
has value one at zero, the reference Vandermonde derivatives agree, and the
matrix test has the original group's identity value at zero. Integrating the
constant identity value over the central orbit gives the prescribed group
orbital integral. This is the exponential-coordinate passage in
Harish-Chandra's group limit formula. [Harish-Chandra, *A Formula for
Semisimple Lie Groups*, Lemma 19 and Theorem 4](https://doi.org/10.2307/2372432)
