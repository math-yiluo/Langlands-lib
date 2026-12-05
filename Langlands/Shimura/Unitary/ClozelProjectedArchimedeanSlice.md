# Archimedean slices of projected unitary restriction

Let \(D\) be a central simple unitary division datum of rank \(r+1\)
over a CM extension. Its algebra is finite-dimensional over \(\mathbb Q\).
The Harris signature charts satisfy \(3 \le r+1\) or have a real place
other than the distinguished one. The rational unitary and similitude
groups are connected reductive and have compact canonical quotients. The
unitary summand \(T_0\) is closed and irreducible. On the similitude side,
the Hilbert submodule lies in the scalar-character component for a
continuous unit-modulus character of the rational scalar ideles.

Fix a joint automorphic realization \(R\) of the finite vectors in the
similitude submodule and its tensor factorization with archimedean factor
\(X_\infty\) and finite factor \(X_f\). For \(y\in X_f\),
`AutomorphicTensorFactors.projectedArchimedeanSlice` sends \(v\in X_\infty\)
to the projected unitary restriction of the realization of \(v\otimes y\).
The image lies in \(T_0\). Tensor product extensionality supplies a nonzero
slice whenever the projected map on the whole tensor product is nonzero.

For a unitary compact element \(k\), the compact covariance of \(R\)
identifies the included compact action on \(v\otimes y\) with adelic
translation. Equivariance of projected restriction then identifies the
slice of \(kv\) with the unitary translate of the slice of \(v\).

For the derivative, suppose the defining compact subgroup of the
similitude realization is maximal and the similitude Hilbert submodule
is irreducible. Its finite vectors are smooth at infinity by
`adelicL2FiniteVectorSmoothness`. The map of archimedean charts in
`ClozelArchimedeanCurve` identifies the tangent of an arbitrary unitary
tangent curve with its included infinitesimal action. The intertwining
property of the tensor realization and Lie covariance of \(R\) identify
the resulting Hilbert derivative with the realized Lie action on
\(v\otimes y\). The common-level derivative lemma in
`ClozelProjectedRestrictionDerivative` passes this derivative through
projected restriction.

If \(X_\infty\) is irreducible for the restricted unitary pair, every
nonzero slice is injective. Its kernel is stable under the compact group
by covariance. For a tangent in the real Lie form, the derivative of
the orbit of a vector in the kernel is zero in the unitary Hilbert space.
Derivative uniqueness gives stability under that tangent. Complex
linearity extends stability to the full complex Lie algebra. The kernel
is therefore zero by irreducibility. The slice gives
`IsUnitaryArchimedeanEmbedding`, with the derivative property for every
curve in that definition.

The construction and covariance statements derive from the tensor
realization, projected unitary restriction, and the archimedean chart
comparison. They supply the archimedean map for comparing the projected
similitude summand with the chosen unitary summand.
