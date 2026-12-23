# Maps between pseudo-universal covers of tori

`TorusFunctorStatement` formulates Proposition 2.2.3 of T. Kaletha,
*Covers of reductive groups and functoriality*, arXiv 2209.14357v2,
pp. 13–14, in the evaluation model of (2.2.1). The source is
`kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.

Let $d:U\to T$ be the continuous homomorphism on points, and let
$f:N\to M$ be the equivariant map on cocharacter lattices, with actions
$\tau,\rho$ respectively. The statement uses these maps and the
continuous map $q$ from the Weil group to the Galois group. It takes
the ordinary torus correspondence on both groups, its naturality for
this pair and bounded cochain lifting as inputs.

The dual map is restriction along $f$. It sends ordinary cocycles to
ordinary cocycles by `ordinaryPull`. The map `boundedPull` sends a
bounded pair to the restricted cochain and the restriction of its
specified negative differential. The dual of restriction on two-cocycles
is `torusKernelHom`, the map on the compact kernels in the cocharacter
model of the pseudo-fundamental group.

The lift `universalTorusMap` covers $d$ and induces `torusKernelHom` on
the kernels. It is uniquely determined by its base coordinate and its
values on all cochain evaluations. For a point $(u,\lambda)$ of the
source cover the formula is

$$ (u,\lambda)\longmapsto (d(u),\lambda\circ\mathrm{boundedPull}). $$

The character identity includes arbitrary ordinary factors. Evaluation
at a bounded pair $a$ times the ordinary character attached to a cocycle
$b$ pulls back to evaluation at the restriction of $a$ times the ordinary
character attached to the restriction of $b$. This is the formula for
naturality before passing to classes of parameters in the character
correspondence.
