# The normalized orbital germ in exponential coordinates

The exponential change of variables in Harish-Chandra's group limit formula uses
the same angles for the compact Cartan and its Lie algebra. The Vandermonde in
group coordinates is the product of the linear Vandermonde and a smooth
multiplier of value one at zero. [Harish-Chandra, *A Formula for Semisimple Lie
Groups*, Lemma 19 and Theorem 4](https://doi.org/10.2307/2372432)

`unitaryNormalizedLieOrbital` multiplies the integral on the acting group by
the linear Vandermonde and divides by the same regular torus mass used in
`unitaryNormalizedOrbital`. `exists_unitaryNormalizedExponentialGerm` obtains
one compactly supported smooth matrix test with its value at zero equal to the
original test value at the identity. Substituting the transported integrals and
the Vandermonde factorization yields the germ equality for every ambient measure
and mass parameter.

The multiplier remains nonzero in a neighborhood of zero by continuity, so the
two regular angle sets agree there.
`collisionDerivative_unitaryLieVandermonde_zero` writes the linear Vandermonde
as the group Vandermonde times the smooth inverse multiplier in this
neighborhood. In the collision derivative at zero, Leibniz's rule leaves only
the term with all derivatives on the group Vandermonde. The inverse multiplier
has value one at zero, giving equality of the two reference derivatives.
