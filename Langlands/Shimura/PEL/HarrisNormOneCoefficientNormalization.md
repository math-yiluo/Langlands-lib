# Hilbert space normalization of inverse discrete-series coefficients

The first paragraph of Kottwitz's proof of Lemma 3.1 replaces a
pseudo-coefficient by a discrete-series matrix coefficient. This module
constructs the Hilbert space normalization for that coefficient. Let
\(G_1=\{g\in G:|\nu(g)|=1\}\), where \(\nu\) is the real similitude
multiplier, and let \(\mu\) be the supplied Haar measure on \(G_1\). This
group includes the multiplier \(-1\) component when it exists. Take a
Harris real Hilbert realization \(P\) with central character \(\chi^{-1}\)
on the full real centre. Essential discreteness for \(\mu\) supplies
unitarity on \(G_1\) and square integrability of the \(K_\infty\)-finite
coefficients. [Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*, p. 659](https://doi.org/10.1007/BF02100620)

The theorem `harrisNormOneUnitVectorCoefficientNormalization` accepts any unit
vector \(v\) in the \(K_\infty\)-finite part. For the existence theorem,
`RealRepresentation.nontrivial_finitePart` gives a nonzero finite vector under
the central character and unitarity hypotheses, and rescaling gives a unit
vector. To extend the coefficient pairing to arbitrary Hilbert space vectors, form
the graph of the map \(x\mapsto(g\mapsto\langle P(g)v,x\rangle)\) in the Hilbert
sum of the representation space and \(L^2(G_1,\mu)\). The graph consists of
pairs satisfying the indicated equality almost everywhere. It is closed
because convergence in \(L^2\) gives a subsequence converging almost
everywhere, and the coefficient at each fixed \(g\) is continuous in \(x\).
The graph is invariant under the diagonal action using left translation on
\(L^2\).

The first projection \(p\) of this graph is injective. It is nonzero
because the diagonal coefficient at \(v\) is square integrable.
`RealRepresentation.isTopologicallyIrreducible_normOne` uses the full
central character to give irreducibility on \(G_1\). The operator \(pp^*\)
commutes with this action, so Schur's lemma makes it a nonzero scalar.
The adjoint \(p^*\) divided by that scalar
gives a bounded inverse to \(p\). This yields a bounded coefficient map \(T\)
intertwining the representation and left translation.

The same Schur lemma makes \(T^*T\) a scalar. Its value is
\(\|Tv\|^2\), which is positive because the continuous diagonal coefficient
is nonzero at the identity and Haar measure has full support. The
normalization \(d=\|Tv\|^{-2}\) therefore satisfies
\[
d\int_{G_1}\overline{\langle v,P(g^{-1})x\rangle}
                  \langle v,P(g^{-1})y\rangle\,d\mu(g)
=\langle x,y\rangle .
\]
Unitarity identifies these inverse coefficients with the coefficient
functions represented by \(T\). The module proves square integrability of
each coefficient and integrability of each paired product.

The theorem `RealRepresentation.exists_normOneInverseCoefficientMap` gives
the bounded coefficient map and its left-translation equivariance for
any compact-finite vector. The zero vector gives the zero map.
