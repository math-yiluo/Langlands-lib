# Extension of central characters by ambient twists

Consider a positive-rank central cover with the Kazhdan–Patterson torus
cocycle. Assume that the symbol is skew-symmetric, its left radical is the
subgroup of `e`-th powers of field units, the coefficient group has exponent
dividing `e`, and `e` is nonzero in the field.

The centre of the ambient cover meets the blockwise determinant-power
preimage in the same subgroup as it meets the preimage of the full
matrix determinant-power subgroup. In one direction the product formula for
the determinant applies. In the other direction a central element projects
to a scalar matrix `a I` by `cover_mem_center_iff_scalar_power`. In rank `r`,
both `a ^ r` and `a ^ (r * (2 * c + 1) - 1)` are field unit powers of degree
`e`. Raising the first to `2 * c + 1` and dividing by the second shows that
`a` is itself an `e`-th power. Every block determinant is then an `e`-th
power. This uses the scalar centre formula and the small-centre intersection
calculation in Kaplan, Lapid and Zou, (4.3c) and (4.3g).

Over a nonarchimedean local field, `determinantPowerPreimageOpenSubgroup`
comaps the open determinant-power subgroup to the local cover. If an ambient
central character is trivial on its intersection with the blockwise
preimage, the subgroup equality makes it trivial on the corresponding
intersection with the full determinant-power preimage. The quotient by the
latter is abelian, since determinant kills commutators. The extension theorem
`CommutatorTwistModel.exists_extend_character` supplies an ambient character
trivial on the full preimage. Its kernel is open because it contains that open
subgroup. Thus `exists_smoothCharacter_extend_center_of_powerLevi` gives a
smooth character on the ambient cover. The character is trivial on the
covering kernel and factors through the determinant modulo `e`-th powers.

## Reference

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Representation Theory 27 (2023), §4.1, pp. 1062–1063, and
Remark 4.4, p. 1064.
