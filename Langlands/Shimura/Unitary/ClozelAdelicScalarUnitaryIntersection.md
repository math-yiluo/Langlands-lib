# The rational intersection in the represented similitude group

Let \(G\) be the represented similitude group, \(S\) its scalar torus, and \(U\) the represented kernel of the multiplier. If the diagonal image of \(q\in G(\mathbb Q)\) equals \(su\) for \(s\in S(\mathbb A)\) and \(u\in U(\mathbb A)\), then \(q=s_0u_0\) with \(s_0\in S(\mathbb Q)\) and \(u_0\in U(\mathbb Q)\).

Applying the multiplier gives a principal idele equal to the square of the idele of \(s\). The real and finite evaluations are ring homomorphisms, so the rational multiplier is a square in every completion. The local rational square criterion in `SimilitudeScalarProduct` gives a rational square root. Place this square root in the scalar torus and divide \(q\) by the resulting rational scalar point. The quotient has multiplier one and hence comes from the rational kernel points by `kernelPointsEquiv`.

This is the rational factorization in Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), Lemma 5.8, printed p. 137, expressed on the actual affine points of the three represented groups.
