# The real plane of a compact imaginary root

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
