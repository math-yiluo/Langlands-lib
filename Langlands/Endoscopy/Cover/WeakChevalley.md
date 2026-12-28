# The weak Chevalley system in matrix coordinates

Kaletha, *Covers of reductive groups and functoriality*,
[arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2), §3.1,
pp. 45–46, uses a weak Chevalley system of the ambient dual group to
define adapted pinnings and to compute the signs in Lemma 3.1.2.
`WeakChevalleyStatement` gives a matrix version of the signed points
needed in this computation. For an additive root parametrization $u$,
the parameters $1$ and $-1$ give $u(1)$ and $u(1)^{-1}$.

Let $P$ be a reduced split pairing with finite index set, $b$ a base
and $D$ a pinned realization of its dual in a matrix L-group. Assume
`DualTits.SimpleLifts` for the matrices of this realization. Thus the
simple Tits elements are uniquely specified and satisfy the braid
relations. The coroot indices of $P$ label the roots of the dual group.
For matrices $Z_i$ indexed by these roots, `IsWeakChevalley` requires

* for simple $i$, agreement up to inversion with the pinned root
  homomorphism evaluated at parameter one, and
* for simple $a$ and arbitrary $i$, agreement up to inversion of
  $n_a Z_i n_a^{-1}$ with $Z_{s_a i}$, where $n_a$ is the simple
  Tits element.

The statement asserts existence of a Chevalley system of the algebraic
pinning agreeing with the normalized simple root maps at one, whose
unit points transported through the root datum and the faithful matrix
representation satisfy these conditions. The conditions alone determine
each unordered pair $\{Z_i,Z_i^{-1}\}$ uniquely. This last assertion
allows independent sign choices and concerns the matrix points only.
