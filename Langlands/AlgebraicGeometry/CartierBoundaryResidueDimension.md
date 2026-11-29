# Residue transcendence degree on a Cartier boundary

`CartierBoundaryResidueDimensionStatement` finds a height-one point
on the nonempty support of an invertible ideal on an integral scheme
locally of finite type over a field. The point's residue transcendence
degree is at least the generic residue transcendence degree minus one.

A chart where the ideal is principal reduces the construction to
`finiteTypePrincipalDivisor`. On an affine chart the residue field
is the fraction field of the prime quotient of the chart ring. The
canonical map on residue fields preserves the ground field algebra.
Consequently the transcendence degrees computed on the chart give
the asserted comparison on the scheme.

The module also proves that a nongeneric point with a residue
transcendence degree at most one below the generic degree has
height one. On a chart the height and coheight of the prime add
to at most the dimension of the chart, and the coheight equals
the dimension of the prime quotient.

This supplies the large residue field of a divisor for a
birational modification. [Milne, *A Proof of the Barsotti–Chevalley
Theorem on Algebraic Groups*, §4, Lemma 4.4](https://arxiv.org/abs/1311.6060v2).
