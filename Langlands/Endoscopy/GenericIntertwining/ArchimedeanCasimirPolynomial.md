# Casimir polynomials on smooth Hilbert vectors and their Hom spaces

For an irreducible unitary Hilbert representation \(\pi\) of a real reductive
group \(G\), `exists_monic_smoothTraceCasimir` gives a monic polynomial
annihilating the regular trace Casimir on \(\pi^\infty\).
`exists_monic_smoothHomCasimir` proves the corresponding result on
\(\operatorname{Hom}(E,\pi^\infty)\) for a finite-dimensional representation
\(\epsilon\) with continuous coefficients and a real linear map
\(d:\mathfrak g\to\operatorname{End}_{\mathbb C}(E)\) satisfying
\[
 d(\operatorname{Ad}(g)X)\epsilon(g)=\epsilon(g)d(X).
\]
The identity concerns the Casimir built from the operators
\(\Delta_X f=d\pi(X)f-fd(X)\).

`smoothHomLie` bundles real linearity in \(X\), using the linearity of the
smooth Lie derivative in the direction variable. `HilbertSmooth.operator_action`
and the covariance of \(d\) show that applying \(\Delta_X\) to a translate
is equivalent to translating the result of \(\Delta_{\operatorname{Ad}(g^{-1})X}\).
Apply this twice in the defining sum for `smoothHomCasimir`. Invariance
of the contraction, `RealReductiveGroup.traceCasimirOperator_adjoint`, gives
equivariance of the sum. The polynomial now follows from
`exists_monic_of_smoothAdjointTests` and `aeval_mem_smoothAdjointTests`.
Taking the trivial one-dimensional representation with \(d=0\), evaluation
at \(1\) intertwines the two Casimirs and is surjective. This transfers the
polynomial to the untwisted space.
