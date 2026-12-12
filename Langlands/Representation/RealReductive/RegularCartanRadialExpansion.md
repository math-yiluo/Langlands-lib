# Central differentiation on regular Cartan slices

The exponential chart identifies the complexified Cartan with a subalgebra
of the complex tangent Lie algebra. At a group element fixing the Cartan
pointwise, the adjoint operator preserves each weight space. It fixes the
zero weight space and acts by a scalar on each root line. The basis
coordinates of this operator give `cartanSliceAdjointEigenvalue`. At a
regular element the fixed Lie algebra is the Cartan, so each negative-root
factor of the slice denominator is nonzero.

For a locally conjugation-invariant smooth test whose restriction to the
translated exponential slice has a finite normalized exponential expansion,
`rightEnvelopingEvaluation_mul_cartanSliceDenominator` evaluates a right
central derivative at the base point. The Cartan Verma radial calculation
multiplies each summand by its Verma central character. Evaluating at the
slice origin and multiplying by the denominator gives the sum of those
weighted numerator coefficients. This gives the local projection calculation
of Knapp (1986), §X.9, on a regular element of an arbitrary Cartan subgroup.
