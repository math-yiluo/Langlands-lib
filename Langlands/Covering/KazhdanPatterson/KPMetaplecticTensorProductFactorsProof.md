# Recovery of the factors of the metaplectic tensor product

`kpMetaplecticTensorProductFactors` proves
`KPMetaplecticTensorProductFactorsStatement`. A change of Levi
comparison preserves the determinant-power tensor action, so the two
realizations can use the same comparison.

The witnessing map for each realization has nonzero value on a pure
tensor. Fix all slots of that tensor except the chosen block to
obtain a nonzero map from the corresponding determinant-power block
restriction to the restricted Levi representation. The one-coordinate
action on the source tensor gives equivariance of this map.

Translates of a nonzero image span the irreducible Levi
representation. Each translated map can be made equivariant on the
chosen block by acting on its source with an individual block lift,
since conjugation on the power block is given by the block
coordinate. Thus the group algebra module of the restricted Levi
representation is a quotient of a direct sum of copies of the first
block restriction. The latter is semisimple by finite-index
restriction. The second block map lifts along the quotient from the
direct sum, and a nonzero coordinate of the lift gives an
intertwiner between the two block restrictions. The finite-index
Clifford twist argument yields the weak equivalence of the two
original block representations.

The determinant-power tensor comparison and the weak equivalence
convention are from Kaplan, Lapid and Zou, Representation Theory 27
(2023), §3, Definition 4.2 and §4.2.
[Journal article](https://doi.org/10.1090/ert/659)
