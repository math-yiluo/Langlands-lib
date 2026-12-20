# Regularity of opposite simple sums in split types B and C

`Langlands.Endoscopy.SplitBC.SplitCentralizerStatement` is a matrix criterion
for the regular nilpotent elements used for the pinning in AGIKMS,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.3,
p. 186, and D.5, pp. 189–191. It extends the opposite sum to arbitrary
nonzero simple coefficients and works over any field of characteristic zero.

For $G=\mathrm{Sp}_{2n}$ or split $\mathrm{SO}_{2n+1}$ write $J$ for the
Gram matrix and $d$ for its size. Take $Y=\sum_i c_iY_i$ with every $c_i$
nonzero and $Y_i$ the negative simple vectors of the matrix splitting.
The statement asserts $Y^tJ+JY=0$ and $Y^k=0$ exactly for $k\ge d$.
The submodule `lieCentralizer` consists of all matrices $M$ satisfying
$M^tJ+JM=0$ and $MY=YM$. The odd powers $Y,Y^3,\ldots,Y^{2n-1}$ are
linearly independent and span this submodule. In particular its dimension
is the rank $n$. This computes regularity directly for these representatives
without classifying rational conjugacy classes.
