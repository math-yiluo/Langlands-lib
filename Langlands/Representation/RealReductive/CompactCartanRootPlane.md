# Real planes of imaginary roots

Let \(\alpha\) be a compact imaginary root for a real Cartan subalgebra
\(\mathfrak h\). `IsCompactCartanRootPlane` describes real vectors \(X,Y\)
in the compact Lie algebra with \(X\ne 0\) and
\[
[Z,X]=-\operatorname{Im}\alpha(Z)Y,\qquad
[Z,Y]=\operatorname{Im}\alpha(Z)X,\qquad
[X,Y]=B(X,X)H_\alpha.
\]
Here \(Z\in\mathfrak h\), \(B\) is the ambient regular trace form, and
`IsCorootVector` normalizes \(H_\alpha\) by
\(-B(H_\alpha,Z)=\operatorname{Im}\alpha(Z)\).

`exists_isCompactCartanRootPlane` takes a nonzero root vector and writes it
as \(X+iY\). The real and imaginary coefficient maps preserve the compact
Lie algebra on the complexification, by tensor induction. Applying them to
the root-space equation gives the two adjoint identities. Since the root is
nonzero and purely imaginary, the first identity forces \(Y=0\) if \(X=0\).
The Jacobi identity makes \([X,Y]\) commute with the Cartan, so
self-normalization puts it in the Cartan. Invariance of \(B\) gives
\(B([X,Y],Z)=-B(X,X)\operatorname{Im}\alpha(Z)\). Nondegeneracy of \(B\)
on the Cartan identifies the bracket with \(B(X,X)H_\alpha\).

The construction derives from `IsCompactRoot` and `IsCorootVector` in
`HarishChandraParameter`, the coefficient maps in `CartanRootMultiplicity`,
and the trace identities in `CartanTraceForm`, `CartanRootCharacterDuality`,
and `CartanCorootZeroLieAlgebra`.

## Noncompact planes on a compact Cartan

`IsNoncompactCartanRootPlane` imposes the same bracket and rotation
identities and requires \(X,Y\in\mathfrak p\), where \(\mathfrak p\)
consists of the elements fixed by the adjoint involution \(X\mapsto X^\dagger\).
On a compact Cartan every root is purely imaginary.
`exists_isNoncompactCartanRootPlane` starts from a root vector \(X+iY\)
outside \(\mathfrak k_{\mathbb C}\). Because \(\dagger\) reverses brackets
and sends each Cartan element \(Z\) to \(-Z\), the symmetric parts
\(X+X^\dagger\) and \(Y+Y^\dagger\) obey the same rotation equations.
If the former is zero, a nonzero root value forces the latter to be zero.
This would put the original root vector in \(\mathfrak k_{\mathbb C}\).
The trace calculation for the compact plane gives the bracket of the
symmetric parts as well.

`exists_normalizedNoncompactCartanRootPlane` uses
\(a=\operatorname{Im}\alpha(H_\alpha)>0\) from the dual trace pairing
and \(s=B(X,X)>0\) for the first vector of the symmetric plane.
Scaling \(H_\alpha\) by \(a^{-1}\) and both plane vectors by
\((sa)^{-1/2}\) gives \(T,U,V\) with
\[
[T,U]=-V,\qquad [T,V]=U,\qquad [U,V]=T.
\]
`normalizedNoncompactCartanRootPlane_sl2` expands those brackets to give
the complex triple \((-2iT,U+iV,U-iV)\). Coefficient conjugation negates
the first vector and interchanges the other two. This trace-form
construction gives the rank-one Lie algebra relations used for a
Cayley transform at a noncompact imaginary root. See Diana Shelstad,
*Orbital integrals, endoscopic groups and L-indistinguishability for
real groups* (1983), §§3.6–3.7, for the transforms in the induction argument.
