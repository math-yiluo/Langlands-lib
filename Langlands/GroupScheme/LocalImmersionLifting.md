# Lifting local points and tangent vectors along immersions

`Langlands.GroupScheme.LocalImmersionLiftingStatement` concerns a morphism
$i:N\to H$ of group schemes over a commutative ring $R$ whose underlying map
is an immersion. Let $O$ be a local $R$-algebra and $f:O\to K$ an injective
$R$-algebra map. The coefficient ring $K$ can be any commutative $R$-algebra.

* Let $g:O\to\kappa$ be a local $R$-algebra map to a local ring. If the
  images of $s\in H(O)$ in $H(K)$ and $H(\kappa)$ lift through $i$, then
  $s$ lifts to $N(O)$.
* Suppose $N$ and $H$ are affine over the base. If an identity tangent vector
  of $H$ over $O$ lifts through the differential of $i$ over $K$, it lifts
  through the differential over $O$. Here the tangent module is the kernel
  of reduction from dual numbers, written additively.

This internal criterion is motivated by the comparison of integral matrix
realizations of split charts. An open subgroup of a closed matrix group maps
by an immersion into the ambient group. One can test membership of an
integral matrix using its generic and residue images, and test membership
of a tangent vector using just its generic image.
