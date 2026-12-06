# Restricting the Harris Harish-Chandra pair to norm one

In Section 1 of *On the λ-adic representations associated to some simple
Shimura varieties* (1992), Kottwitz defines \(K_\infty\) as the centralizer
of \(h\) on printed p. 654 and identifies the real multiplier kernel with
a product of signature unitary groups on printed p. 655. In the Harris
matrix model, `harrisUnitaryCompact` is the stabilizer of the defining
homomorphism in that kernel. The stabilizer and the complex Lie algebra
of the kernel embed in the similitude pair through
`harrisNormOnePairInclusion`.

`HarrisNormOneGKRestrictionStatement` says that a module for the actual
similitude Harish-Chandra pair gives a module for the norm-one matrix pair
on the same vector space by composing both actions with this inclusion.

The inclusion of stabilizers is continuous by the real chart
homeomorphism. A tangent curve of the unitary stabilizer has constant
multiplier and retains all its matrix entries under inclusion. Its
matrix tangent therefore lies in the real form of the similitude Lie
algebra. The complexified Lie chart identifies that tangent with the
complexification of an actual real direction. The entrywise derivatives
give the derivative in the finite product of matrix spaces. Composing with
the inverse matrix chart and a real linear functional gives each test in
the actual tangent relation.

On the module, restriction takes a subspace of each stabilizer orbit span,
so finiteness follows from finite dimensionality of the original orbit
span. The scalar matrix coefficients restrict by continuity and by the
tangent comparison. The pair inclusion intertwines the adjoint actions,
which gives covariance of the restricted actions.

`complexLieChartEquiv_mem_kAlgebra` gives the compact Lie subalgebra membership criterion used for both the inclusion and projection.
