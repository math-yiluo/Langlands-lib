# Rational decomposition by blocks of roots

`RootCoordinateSplitStatement` isolates the decomposition needed for the
symmetric and asymmetric roots in the proof of AGIKMS, Lemma D.3.1, p. 187.

Let $K/F$ be Galois. Take a finite Galois root set $R$ written as the
disjoint union of Galois root sets $S$ and $T$. On a finite-dimensional
$F$-space $V$ of dimension $|R|$, suppose the linear maps $P_\alpha:V\to K$
for $\alpha\in R$ separate vectors and satisfy
$P_{\sigma\alpha}(v)=\sigma(P_\alpha(v))$. Then $V=U\oplus W$ over $F$.
On $U$ the coordinates in $T$ vanish and the coordinates in $S$ separate
vectors. On $W$ the reverse holds. The dimensions of $U$ and $W$ are
$|S|$ and $|T|$ respectively. Either block may be empty.
