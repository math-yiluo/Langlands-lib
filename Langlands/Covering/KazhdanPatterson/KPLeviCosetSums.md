# Recovering a covered spherical parameter from double coset sums

The fixed line of an induced representation can give a product of block
coefficients after evaluation by a linear functional. Changing the blocks
may change the values of this product. To identify its Hecke character we
only need the sums occurring in the double coset operators.

`KPSameCosetSums K Φ Ψ` means equality of the finite sums of the two
functions on the representatives $kg$ for $K/(K\cap gKg^{-1})$ used by
those operators, for every $g$. The representatives are fixed in the
definition. For right invariant functions the sums are independent of
those choices.

`KPSameCosetSums.of_levi` treats functions of the form
$ a(g)\prod_i f_i(t_i(g)) $. Assume equality of the two compact means in
each block in the sense of `KPSameCompactMeans`. Assume also that every
mixed product is right invariant and that each left translation of a
single factor by its level can be realized by a left translation of the
product by $K$. For each $g$, compact invariance of the right coset sum
then supplies precisely the translation identity in
`KPSameCompactMeans.sum_prod`. Replacing one block at a time gives the
required sum equality.

`CoverSphericalModel.cornerCharacter_eq_cartanSum_of_cosetSums` compares
an admissible representation with a one-dimensional fixed space to a
function satisfying the lattice coefficient law. The latter function is
itself a fixed vector for right translation on all functions, with point
evaluation at the identity as functional. Its double coset sums compute
`cartanSum`. If they agree with the sums of the normalized coefficient of
the given representation, the corner character has this same value.

Under the tame cocycle and central character hypotheses of
`kpCoverStandardParameter_of_cosetSums`, the Cartan sum comparison
`kpTame_cartanSum_eq` identifies the standard test values with those of
the lattice tuple. The final, central test uses the central character and
the lattice law at the scalar power. The standard test values determine
the ambient parameter. This argument derives the criterion from compact
averaging and the spherical model and assumes no irreducibility of the
ambient representation.
