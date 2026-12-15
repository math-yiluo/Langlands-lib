# Determinant-weighted relative unit comparisons on a Levi subgroup

`KPTameLeviRelativeUnit` is a consequence of parabolic descent and the
product formula for `RelativeUnitComparison`. The purpose is to allow a
separate transfer multiplier on each diagonal block.

Let $F$ be a nonarchimedean local field, $B$ a block shape of size $r$,
$M$ its Levi subgroup, and $\iota$ the block embedding into $G=GL_r(F)$.
Suppose $\iota g,\iota u$ are regular semisimple. Let $\chi$ be a character
of $F^\times$ with finite-index kernel, trivial on units, and let $z_i$
be complex numbers. Write $\Delta$ for the square root of the normalized
absolute value of the Weyl discriminant. Suppose each block satisfies the
relative comparison of the spherical units with weight $\chi\circ\det$
and coefficients $\Delta(u_i)z_i,\Delta(g_i)$. Then the ambient pair satisfies
the comparison with the same weight and coefficients
$\Delta(\iota u)\prod_i z_i,\Delta(\iota g)$. Thus, given a common centralizer
on which the weight is trivial, these coefficients times the weighted
orbital integral at $\iota u$ and the ordinary orbital integral at $\iota g$
are equal for any common regular right-invariant quotient measure.

## Proof of `kpTameLeviRelativeUnit`

`block_product` applies `RelativeUnitComparison.pi` with Haar measures on the
blocks and their centralizers. Regularity makes each centralizer commutative.
The determinant of the embedding factors, as does the square root of the
absolute value of the product of block discriminants.

Equality of the ambient centralizers implies equality of the Levi centralizers
by injectivity of the embedding. The character is represented in the circle,
using finiteness of its image. Triviality on units gives continuity at one and
triviality on determinants of the standard maximal compact. In `weighted_descent`
the latter removes the compact weight in the parabolic constant term. The
radical change of variables contributes the reciprocal square root of the
absolute relative discriminant, which cancels against the corresponding part
of the ambient Weyl factor. The normalized constant term of the spherical unit
is the product of block units.

Choose ambient Haar measure of compact volume one. Transport Haar measure on
the common centralizer to the Levi centralizer and take compatible quotient
measures on both sides. Weighted descent at $u$ and ordinary descent at $g$
then use the very same quotient measures. The block product identity compares
the resulting Levi integrals. Finally the zero measure gives zero on both
sides, and uniqueness up to positive scaling handles any other regular
right-invariant measure on the ambient quotient.
