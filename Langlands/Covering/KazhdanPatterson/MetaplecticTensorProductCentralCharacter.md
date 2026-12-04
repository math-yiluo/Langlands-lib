# Central characters of metaplectic tensor products

Fix a comparison cochain and a nonempty family of smooth irreducible
genuine representations of the block covers over a nonarchimedean local
field. The ambient cover has positive rank, and the ambient and block
cocycles satisfy the Kazhdan–Patterson torus law for the same skew-symmetric
symbol and integer parameter. The left radical of the symbol is the
subgroup of `e`-th powers of field units. The coefficient group is
countable and satisfies `a ^ e = 1`, and `e` is nonzero in the field.

An element of the ambient centre in the blockwise determinant-power subgroup
projects to a scalar with `e`-th power entry. Lift it along the central product
projection from the determinant-power subgroups of the block covers. Injectivity
of the ordinary Levi embedding gives the scalar matrix in each block. Those
lifts lie in the centres of their block covers by the scalar centre formula.
The block central characters act as scalars on the factors. By the tensor
action formula, the ambient element acts by the product of those scalars on
the block tensor. This is `exists_scalar_coveredLeviBlockPowerTensor`.

Any nonzero intertwiner witnessing the metaplectic tensor product realization
identifies this scalar with the realized central character at the element.
`centralCharacter_eq_of_tensor_products` applies this twice to compare two
realizations. The quotient of their characters is trivial on the central
intersection, so `exists_smoothCharacter_of_tensor_products` extends it to a
smooth character on the ambient cover trivial on the determinant-power
preimage. This follows the determinant character comparison in Kaplan, Lapid
and Zou, Remark 4.4 and (4.8). [Journal article](https://doi.org/10.1090/ert/659)

`FiniteTensor.external_apply_of_smul` gives the scalar on an external tensor product as the product of the scalars on its factors.
