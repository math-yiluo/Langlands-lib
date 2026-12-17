# Cancellation of compact open volumes in local counts

`Langlands.Ngo.Nonstandard.haarCount` proves
[`HaarCountStatement`](HaarIndex.md). Suppose $\mu,\nu$ are matching Haar
measures along $f:G\to H$ for Hausdorff topological groups with their
Borel spaces. Let $U\le G$ and $V\le H$ be compact open. Put $I=f(U)$,
$C=I\cap V$ and
$$
 a=[V:C],\qquad b=|U\cap\ker f|\,[I:C].
$$
The [matching condition](HaarTransport.md) supplies the local isomorphism
subgroup and the two Haar hypotheses for [`haarIndex`](HaarIndexProof.md).
Its forward implication gives $a\mu(U)=b\nu(V)$ in the extended nonnegative
reals, with $a>0$.

Write $u=\mu(U).\mathrm{toReal}$ and $v=\nu(V).\mathrm{toReal}$. Applying
`ENNReal.toReal` and then `Complex.ofReal` to the equality gives the common
complex scalar $s=au=bv$, since both maps preserve multiplication and
natural numbers. The open subgroup $U$ contains the identity, so its Haar
measure is positive. Compactness makes the measure finite. Thus $u>0$ and
$s\ne 0$.

For $M,N,x,y\in\mathbf C$ with $M=ux$ and $N=vy$, substitution gives
$$
  aM=bN\quad\Longleftrightarrow\quad sx=sy
  \quad\Longleftrightarrow\quad x=y.
$$
The final equivalence cancels $s$. The two factorizations of the counts
are hypotheses, and neither orbital factor needs to be nonzero.
