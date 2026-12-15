# Integrated square tests

For a second countable locally compact group with inversion invariant Haar
measure, let $f$ be a complex linear map from a test space into continuous
compactly supported functions. `IsKPSquareTestSpace` asks that its image be
closed under left translation and that every neighborhood of the identity
contain the support of a test with both integral and $L^1$ norm equal to one.

For a family of strongly continuous irreducible unitary representations
$\sigma_i$, assume that every $\sigma_i(f(t))$ is Hilbert–Schmidt. Then
`IsKPSquareTestSpace.squareSystem` realizes the functions
$$
q_i(t)=\operatorname{tr}\bigl(\sigma_i(f(t)^* * f(t))\bigr),\qquad
h^*(g)=\overline{h(g^{-1})},
$$
as an `IsKPSquareSystem` for square class separation.

This is an application of `IsKPSquareOperatorFamily.squareSystem`.
`kpSquareKernel_action` uses inversion in the integral of each matrix
coefficient and unitarity, as in `SphericalIntegratedAction`, then applies
the integrated convolution identity. The resulting adjoint product is trace
class by the Hilbert–Schmidt product theorem. Integration is linear in the
test, commutes with continuous intertwiners and converts left translation
into the left action. To show that each operator family is nonzero, choose a
nonzero vector and take an average where its orbit stays within half its
norm of the vector. `NormalizedAverage.integral_smul_ne_zero` applies there.
The hypotheses leave the choice of test space and the Hilbert–Schmidt
estimates to the application.
