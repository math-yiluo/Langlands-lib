# Exponents for split component actions on covering functions

The positive split component of a standard parabolic is parametrized by its
real character logarithm. `exists_coverPositiveSplitSection` constructs a
continuous homomorphic lift of this parametrization to the finite central
covering. Positive powers are homeomorphisms in the logarithmic coordinates,
so the power splitting theorem applies.

`CoverSplitExponentDecompositionStatement` assumes a finite free rational
character lattice and a continuous homomorphism from its real dual, written
multiplicatively, to a topological group. For a continuous function with
finite-dimensional span under these left translations, it gives a finite
sum of components in the same span. For each component, removing its
complex exponential leaves a polynomial in the logarithmic variable with
one degree bound for all evaluation points.

`HasCoverSplitExponentOfDegree` records a bound on the degree of these
polynomials, which can be increased without changing the exponent.

The proof uses a basis of the rational character lattice to identify the
logarithmic action with translations in real coordinate space. The finite
translation decomposition gives exponential polynomials there, and the dual
coordinate map transports the polynomials to the character logarithms.
Bernstein–Lapid, §6.2, uses the logarithm and the polynomial orbit criterion
for left translation twisted by \(\delta_P^{-1/2}\). The Lean statement uses
plain left translation, so the normalized label \(\mu\) becomes
\(\mu+\rho_P\), as in §6.3, (6.10). The polynomial-exponential description
also appears in §6.6. [Journal article](https://doi.org/10.1090/jams/1020)
