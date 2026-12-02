# The scalar torus of the similitude group

Module `Langlands.Shimura.Unitary.SimilitudeScalarTorus`.

The morphism `AlgebraInvolution.SchemeModel.scalarTorus` takes a unit
\(a\) to the scalar similitude with unit coordinate \(a1_A\) and
multiplier \(a^2\). The construction uses the same
`AlgebraInvolution.scalarSimilitude` as the product with the unitary
group in `SimilitudeScalarProduct`. Its naturality follows from
coefficient change of scalar elements and preservation of squares.
The represented morphism gives these coordinates on every test
scheme.

The scalar map into the tensor algebra is injective over every
coefficient algebra when the algebra \(A\) over the ground field is
nonzero. Thus the group-scheme morphism is a monomorphism. The
multiplicative group is split diagonalizable, so the closed-immersion
theorem for diagonalizable subgroups of affine groups proves
`scalarTorus_isClosedSubgroup`. The scalar units commute with every
similitude on every test scheme, which proves `scalarTorus_isCentral`.

This realizes the subgroup \(S\) of scalar homotheties used in Clozel's
construction of the intermediate adelic group (1991, §5.2, (5.15)).
