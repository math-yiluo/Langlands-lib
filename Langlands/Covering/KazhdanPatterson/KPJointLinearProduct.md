# The two factors of the ordinary action

On the canonical rank-two automorphic $L^2$ space, `kpJointLinearArch`
and `kpJointLinearFinite` integrate the restrictions of right translation
to the infinite and finite adelic factors. Each uses an arbitrary
integrable weight and a Haar measure on the corresponding factor.
`kpJointLinearArch.kernel` identifies the first operator with
`integratedKernel` for a smooth compact kernel. Both constructions give
the same weighted integral of the same translations.

`kpJointLinearScale` is `ProductAssembly.splitScale` for the linear
assembly and the determinant norm splitting with degree one, using
`Measure.haar` on the full adelic group as reference. The scalar is
nonzero by `splitScale_ne_zero`.

For a continuous compactly supported full linear joint test with
integrable factors, `kpJointLinearOperator.product` expresses its split
operator as this scale times the finite action of `finiteLinearTensor`
after the archimedean action of the joint source in `jointCoordinates`.
The proof applies `Factors.split_operator` to `kpJointFullLinearTest.factors`.
The representation pulled back from the determinant norm-one subgroup
agrees on every vector with canonical translation by `kpTraceLinearAction.split`.
The proof identifies the two representations separately on each factor,
then substitutes them in their integrated operators.
