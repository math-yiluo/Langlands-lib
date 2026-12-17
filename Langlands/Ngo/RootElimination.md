# Removing the simple root vectors outside a toral centralizer

Let \(p\) be a split pinning over a field \(k\). Let \(t\) be the image
of a tangent vector \(\xi\) of the pinned torus. Assume a rational
additive functional \(l\) on the character lattice is nonnegative on
simple roots, and that for every root \(\alpha\) we have
\(l(\alpha)=0\) exactly when \(d\alpha(\xi)=0\).

`Langlands.Ngo.RootEliminationStatement` asserts that, for the set \(S\)
of simple roots annihilated by \(l\), some \(g\in G(k)\) satisfies
\[
 \operatorname{Ad}(g)\left(t+\sum_{\alpha\text{ simple}}e_\alpha\right)
   =t+\sum_{\alpha\in S}e_\alpha .
\]
The vectors \(e_\alpha\) belong to the pinning. The statement includes
membership of \(t\) in degree zero of the principal grading and the
vanishing of its bracket with the sum on the right.

This auxiliary calculation gives a commuting pair for the Jordan
reduction in Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de
Lie*, §2.3, p. 32. The rational functional permits the argument to
track positive roots outside its zero set even when the differential
of a character is computed in positive characteristic.
