# Smooth induction and the tensor action on the norm-one group

`harrisUnitarySmoothInduced` comprises the \(W\)-valued functions \(u\) satisfying
\(u(\delta g)=\rho(\delta)u(g)\) for \(\delta\in\Delta\) such that, for every linear
functional \(\ell\) and every point \(x\), the function \(Y\mapsto\ell(u(\exp(Y)x))\) is
smooth at \(0\). The linear map `harrisUnitaryTensorToInduced`
sends \(f\otimes w\) to \(g\mapsto f([g])\rho(g)w\). Its values lie in this module
because scalar quotient functions and the coefficients of \(\rho\) are
smooth in the same charts.

The inverse takes the scalar basis coordinates of
\([g]\mapsto\rho(g^{-1})u(g)\). The untwisted function descends because
of the left transformation law. Its scalar coordinates are smooth by the
finite basis expansion and smoothness of the coefficient matrices of
\(g^{-1}\). The two compositions in `harrisUnitarySmoothInductionEquiv`
reduce to the basis expansion and the inverse identities of \(\rho\).

On pure tensors, the diagonal action first evaluates the scalar function
at \([gh]\) and applies \(\rho(h)\) to the coefficient. After applying the
induction map this is right translation of the original induced function.
Along a tangent curve, the product rule for scalar coefficients gives the
sum of the differentiated right action and the coefficient Lie action.
`hasDerivAt_harrisUnitaryTensorToInduced` extends this identity to all
tensors by linearity and uses the derivative of
`harrisUnitarySmoothRightAction` on the actual carrier.

This is the coefficient trivialization and tensor action of Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, VII.2.3 and VII.2.7, printed pp. 140 and 142.
The source ID is `borel-wallach-2000-continuous-cohomology-2nd-ed` and the
retained PDF SHA-256 is
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
