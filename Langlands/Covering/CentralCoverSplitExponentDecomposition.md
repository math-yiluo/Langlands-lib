# Exponents for split component actions on covering functions

The positive split component of a standard parabolic is parametrized by its
real character logarithm. `exists_coverPositiveSplitSection` constructs a
continuous homomorphic lift of this parametrization to the finite central
covering. Positive powers are homeomorphisms in the logarithmic coordinates,
so the power splitting theorem applies.

`CoverSplitExponentDecompositionStatement` applies to a continuous function
whose left translates by such a homomorphism span a finite-dimensional
space. The function is a sum of finitely many components in that span.
For each component, removing the exponential of its complex character
parameter leaves a polynomial in the logarithmic variable at every
evaluation point.

`HasCoverSplitExponentOfDegree` records a bound on the degree of these
polynomials, which can be increased without changing the exponent.

The proof uses a basis of the rational character lattice to identify the
logarithmic action with translations in real coordinate space. The finite
translation decomposition gives exponential polynomials there, and the dual
coordinate map transports the polynomials to the character logarithms. This
is the split-component exponent description used by Bernstein and Lapid,
*On the meromorphic continuation of Eisenstein series*, §§6.2 and 6.7,
for the unnormalized action. [Journal article](https://doi.org/10.1090/jams/1020)
