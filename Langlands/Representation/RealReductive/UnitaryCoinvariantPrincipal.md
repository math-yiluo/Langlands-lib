# Preserving a weight in minimal principal series induction

This module supplies the algebraic and unitary reductions for the ordinary coinvariant bound in Wallach, *Real Reductive Groups I* (1988), §5.5.2, pp. 152–153. It refines the maximal quotient argument of `AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof` by prescribing one split eigenvalue.

## A quotient at the given weight

Write \(Q=X/\mathfrak n X\), with split operators \(D(H)\). Osborne finite generation gives finite dimensionality of \(Q\) in the setting of `principal_at_weight`. The given nonzero functional descends to \(Q\) and annihilates the image of \(D(H_0)-c_0\). This image is therefore proper. Commutation of the split operators with each other and with the compact Levi \(M\) makes it stable under both actions.

`maximal_at_weight` chooses a maximal proper stable subspace \(U\) containing this image. Each split operator acts by a scalar on \(Q/U\) by the commuting endomorphism lemma for a simple quotient. Testing on a vector outside \(U\) shows that the scalars form a real-linear complex functional \(\mu\) with \(\mu(H_0)=c_0\). Every \(M\)-invariant subspace of the quotient is now stable under the split action as well, so maximality gives irreducibility for \(M\).

The compact action on the quotient has continuous matrix coefficients by lifting vectors to \(X\). Realize it as a finite-dimensional unitary representation \(\sigma\) and put \(\nu=\mu-\rho\). The map from \(X\) to this realization satisfies the nilradical, compact Levi and split conditions for `minimalPrincipalSeriesFrobenius`. The resulting intertwiner \(T\) to the Harish-Chandra module of \(V=I(\sigma,\nu)\) is nonzero. Otherwise the continuous compact restriction prescribed by Frobenius would vanish almost everywhere and hence at the identity, contradicting surjectivity of the quotient map.

## Bounded coefficients in the paired induction

`bounded_dual` realizes \(X\) in its unitary completion \(\pi\) and transports \(T\) to an intertwiner \(U\) from the Harish-Chandra module of \(\pi\). Let \(W=I(\sigma,-\overline\nu)\). The Hermitian pairing gives a linear isometry \(e:V\to W\) onto \(W\) satisfying
\[
  \langle e V(g)v,W(g)y\rangle=\langle ev,y\rangle.
\]
Compact unitarity and admissibility allow both directions of this isometry to preserve Harish-Chandra vectors, as in `BifiniteInductionObstruction`.

Choose \(x\) with \(Tx\ne0\) and take \(a=eTx\). For a Harish-Chandra vector \(y\) in \(W\), use `hilbertQuotientCoefficientTransfer` with maps \(\mathrm{id}_V,U\) on Harish-Chandra modules and test vector \(e^{-1}y\). The identity map has zero kernel. The pairing and conjugate symmetry identify the absolute value of \(\langle a,W(g)y\rangle\) with that of a coefficient of \(\pi(g^{-1})\) between the image of \(x\) and a fixed transferred vector depending on \(y\). Cauchy–Schwarz and unitarity bound this uniformly in \(g\).
