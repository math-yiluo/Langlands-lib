# Finite Whittaker section at a Kubota level

The local test section in the rank-two calculation of Kazhdan and Patterson,
*Metaplectic forms*, §II.3, pp. 128–130, is supported on a product of the
inducing torus, the upper root subgroup, the reversing Weyl lift and a lifted
principal congruence level. `kpKubotaTestVector` defines this function by
evaluating the character on a torus factor of a supported element and setting
the value to zero off the product.

The cell calculation uses three properties. The torus normalizes the upper
root subgroup, the Weyl element conjugates the level into itself, and the
character is trivial on a torus element whose product with an upper root
element belongs to the level. Comparing two factorizations yields such an
element by taking the quotient of their torus factors. This proves independence
of the factorization and gives the left torus law, left upper invariance, and
right level invariance.

For the finite Kubota splitting, integral matrix entries recover the upper
root parameter in the congruence ideal. The split upper lift belongs to the
level, so removing that lift puts the torus factor in the level as well.
The inducing character is trivial there by the level hypothesis. Both the
diagonal entries and their inverses are integral, so the local absolute values
are one and the Borel half modulus is one as well.
`exists_kpKubotaTestSection` applies the cell calculation with the normalized
local character and gives a section of value one at the Weyl lift. The
normalization of the level by that lift puts its support in the order
torus, upper root subgroup, level, Weyl lift.
