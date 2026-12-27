# Three families of orbital integrals for ordinary transfer

`ProductRowsStatement` gives the Fourier comparison on the actual
`KernelRows.rows` used on the source and two target factors. It is a
derived result for the transfer step of AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3.

Work over a characteristic-zero nonarchimedean local field \(F\) with
algebraic closure \(K\). The four affine groups \(G,H,L,R\) are connected
reductive and locally of finite type. Assume the projections of \(H\)
to \(L,R\) give a product on every test scheme. There is a continuous
linear equivalence \(e\) on rational Lie algebras given by their
differentials with the following property.

Fix ordinary data \(D\) for \(G,H\) and kernels \(P,Q,A,B\) on the four
groups for a common additive character. Assume `OrdinaryIntegrals` for
\(D,P,Q\) with the given measured row parametrization and invariant.
This includes the comparison of ordinary and identity kernels, regularity,
finiteness, bounds and the Cartan integral hypotheses. Assume further
that the ambient measure of \(Q\) projects to the product of the ambient
measures of \(A,B\), that \(Q,A,B\) normalize the largest compact open
subgroups of regular centralizers to volume one, and that the form of
\(Q\) is the pullback under \(e\) of the product form \(\beta\) of \(A,B\).

`FactorIndex` augments an ordinary row by independent rational orbit
transversals for the two projected stable classes. Forgetting the
transversals is surjective. Each ordinary row has `ClassProduct` at its
target point. The three families have regular representatives and
convergent orbital integrals. Write \(X_i\) for the weighted source row
distribution and \(C_i\) for the tensor product of the two stable row
distributions. The source weights retain the ordinary transfer factors.
Both projected rows have coefficient one before inclusion of the
discriminant factors in `KernelRows.term`.

The self-dual measure of \(Q\) projects to the product of those of
\(A,B\). The quotient of the gamma factors of \(P,Q\) equals
`fourierTransferFactor` for the source pairing and \(\beta\).
Equality \(X_i(f)=C_i(g)\) for all \(i\) is equivalent to ordinary matching
of \(f\) and \(g\circ e\). The product form is symmetric and nondegenerate,
and `KernelMatching` holds for these row distributions, the indicated
factor, `P.hat` and the Fourier transform for \(\beta\) with any additive
Haar measure equal to that product.
