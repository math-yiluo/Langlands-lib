# Spherical c-function for unitary similitude groups

`unramifiedSimilitudeSphericalCFunction` proves the spherical intertwining
formula for both models of an unramified similitude datum and for all
standard Levis. It includes existence of compatible matrix root data and
works for every such choice. The formula is that of W. Casselman,
*The unramified principal series of p-adic groups. I. The spherical
function*, Compositio Math. 40 (1980), §3, Theorem 3.1, pp. 397–398.

## Proof

The full group uses `full_sphericalCFunction` from `PrincipalSeriesMatrixSteps`.
The matrix induction there descends by elementary reflections. The product
of the two intertwining radicals gives the change of variables for a left
factor, and the integral for the absolute value character justifies
integrability. `PrincipalSeriesElementaryFactors` supplies the scalar for
each elementary reflection, including the multipliable case from the
three-dimensional unitary calculation.

For a Levi, take the same matrix induction in its own chart. Each elementary
reflection used in a descent preserves the blocks because the corresponding
entry is allowed. Lift all three permutations in the product to the Levi and
transfer the factorization of radicals by `levi_hasRadicalProduct`.

The Levi character lifts to the ambient torus after division by the ratio
of half moduli. For an elementary coroot at a uniformizer, the reflection
negates the diagonal orders. The reflected torus element therefore has the
valuation of the inverse. The ratio is unramified, as seen by restricting
the trivial character with the normalization correction. It is also
invariant under the Levi Weyl group. Thus its value on the coroot equals
its inverse, and positivity makes this value one. It follows that the
ambient integral computed with the lift has precisely the parameter of
the Levi root. `levi_hasSphericalIntegral` transfers the integral with this
scalar, preserving the compact open normalization of Haar measure.

The torus normalizes the opposite radical by restriction from the full
group, and the two radicals still intersect trivially. The Levi unipotent
radical is a limit of compact subgroups. These facts give the remaining
hypotheses of `MatrixChart.sphericalCFunctionStatement`. Finally,
`baseEntryDegrees` and `upperEntryDegrees` express both sets of residue
cardinalities in powers of the base cardinality, and the unit $2$ in the
base field maps to a unit in the extension algebra.
