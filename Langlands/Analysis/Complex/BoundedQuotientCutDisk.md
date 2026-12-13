# A bounded quotient on part of the unit disk

`cutDisk p R` is the part of the closed disk of radius $R$ about zero on which $p\ge0$.
`boundedHolomorphicQuotient_cutDisk` assumes $p$ continuous on the open unit disk,
$G$ holomorphic there, $G(0)\ne0$ and $|G|\le1$. On the portion with $p\ge0$,
$H$ is analytic at each point and $|GH|\le1$. On $p=0$ assume $|H|\le1$.
Then at each point $w$ in that portion,
$$
 |H(w)|\le \exp\left(\frac{10(1-\log |G(0)|)}{1-|w|}\right).
$$
The center may lie outside the portion where $H$ is controlled.

This adapts the canonical decomposition argument of `BoundedHolomorphicQuotient`
to allow a boundary inside the disk. As in that module, choose a radius
$(1+|w|)/2<R<1$ without zeros of $G$ on its circle. The zero-free factor $J$
has $|J|=|G|$ on the circle and $|J(0)|\ge|G(0)|$. The maximum principle first
gives $|J|\le1$ on the closed disk. Every frontier point of `cutDisk p R`
lies on the circle or on $p=0$, so a second application gives $|JH|\le1$
throughout this set. Apply `boundedHolomorphicQuotientDiskGrowth` to the
rescaled $J$ and its reciprocal. The inequality
$1-|w|/R\ge(1-|w|)/2$ accounts for the factor two in the constant.
