# Conjugation by the central quotient of the unit group

Let \(A\) be a finite-dimensional associative algebra over a
nonarchimedean local field \(F\), with the module topology.
Write \(G=A^\times\) and \(Z=Z(G)\). The homomorphism
`centralQuotientConjugation` sends the class of \(g\in G\)
to the ring automorphism \(X\mapsto gXg^{-1}\) of \(A\).
The field and algebra universes are independent.

A central unit \(u\) commutes with any \(X\in A\). Indeed,
the unit locus of the finite-dimensional algebra is open,
so \(1+tX\) is a unit for small nonzero \(t\in F\).
The equality \(u(1+tX)=(1+tX)u\) gives \(uX=Xu\)
after cancellation. Hence conjugation descends through the
actual group centre. The projection \(G\to G/Z\) is an open
quotient map. Its product with the identity of \(A\) is
also a quotient map, so the descended action is jointly
continuous on \((G/Z)\times A\).

In Harish-Chandra's *Admissible invariant distributions on reductive
\(p\)-adic groups*, §1.4, printed p. 10, \(Z_{\mathrm{sp}}\) is the group
of \(F\)-points of the split component of the center. The adjoint action
in the integrals over \(G/Z_{\mathrm{sp}}\) in Lemma 1.15 and Corollary
1.16, printed p. 11, is the pullback of `centralQuotientConjugation`
along \(G/Z_{\mathrm{sp}}\to G/Z(G)\).
