# Rational characters of the Levi in the mixed family

This is a construction for the block twists in AGIKMS, Theorem 6.5.1.
Fix a parabolic root presentation and a rational character $\delta_i$
of the Levi for each moving or residual standard block. For a determinant
twist one takes the corresponding determinant character. The arguments
work for any choice of the characters.

`Mixed.Valuations.rational` uses their integer orders on the actual
Levi point subgroup, via `parabolicLeviPointHomeomorph`. The norm list
consists of the corresponding normalized absolute values. A norm is
one precisely when the order vanishes, so these data define the mixed
valuation family. Its common kernel contains that of the full rational
norm family. `onLevi` includes the resulting twists in the full family
and `onLevi_ray` gives their values along shifted rays.

For a cocharacter $y$ of the split component and its inclusion $a$ in
the Levi, `rational_order` applies functoriality of the order under
restriction followed by uniformizer evaluation. Thus `onLevi_norm`
gives the norm at $y(\varpi)$ as

$$q^{-\sum_i \Re(x_i)\langle a^*\delta_i,y\rangle}.$$

`coefficient` records the signed coordinate vectors for a block, its
dual, or the zero weight. When the restriction pairings form $m$ times
one of these vectors, `block_norm` simplifies the exponent to $-m$
times the real part of the corresponding signed weight. This leaves
the integer pairings as the geometric input to the block test.
