# Restricting Harris actions to the determinant-one product

Throughout, the ambient group is `HarrisUnitaryGroup n I d`, the product
over the places of the signature unitary groups. It is the multiplier-one
subgroup of the real similitude group, written in signature matrix
coordinates. The restriction group is `HarrisDetOneProduct n d`, the
product of the determinant-one subgroups. The product cover
`(z, s) ↦ z · s` goes from the product of the scalar circle tuples and
`HarrisDetOneProduct n d` to `HarrisUnitaryGroup n I d`.

The restriction `harrisDetOneProductRestrict` precomposes an action of
`HarrisUnitaryGroup n I d` by bounded complex-linear operators on a complex
normed space with the inclusion of the determinant-one product. Suppose
the scalar circles act through a function `c`, so that the scalar tuple `z`
acts as multiplication by `c z`. Then the action pulled back along the
product cover is `c z` times the restricted action at `s`. This holds in
every dimension.

The comparisons in this paragraph and the next two assume positive
dimension `0 < n`, where the product cover is a surjective open quotient
map. Surjectivity identifies the invariant subspaces of the two actions, so
the action of `HarrisUnitaryGroup n I d` is topologically irreducible
exactly when its restriction is. Let two actions of
`HarrisUnitaryGroup n I d` have the same scalar function `c`. A complex
linear map between them intertwines the two actions if and only if it
intertwines their restrictions. If `c` is continuous, joint continuity of
the action is equivalent to joint continuity of the restricted action. The
forward direction composes with the inclusion. The reverse direction
descends joint continuity along the open quotient times the identity of
the space.

Let `K` be a subgroup of `HarrisUnitaryGroup n I d` containing the
circles. A point of the cover lying over `K` has its determinant-one
component in the inverse image of `K`. For `0 < n`, each orbit vector under
`K` is therefore a scalar multiple of an orbit vector under that inverse
image, and conversely. The two orbit spans are equal, and so are the
submodules of finite vectors.

For an action on a complex inner product space, assume `0 < n` and that
`c z` has modulus one for every `z`. Then the scalar factor preserves inner
products, so the action of `HarrisUnitaryGroup n I d` is unitary if and
only if its restriction is unitary.

The integrability comparison
`harrisDetOneProductRestrict_matrixCoefficient_memLp_iff` holds in every
dimension. It concerns a jointly continuous action of
`HarrisUnitaryGroup n I d` on a complex inner product space, which need not
be complete, with `c z` of modulus one. The place set `I` is finite, and
`HarrisUnitaryGroup n I d`, the circle tuples and `HarrisDetOneProduct n d`
carry Borel measurable structures. Fix a probability measure `ν` on the
circle tuples and an s-finite measure `μ` on `HarrisDetOneProduct n d`. The
theorem compares the pushforward of the product measure `ν.prod μ` along
the product cover, a measure on `HarrisUnitaryGroup n I d`, with `μ`
itself. A matrix coefficient lies in `Lp` for the pushforward exactly when
its restriction lies in `Lp` for `μ`. Joint continuity makes both
coefficients continuous, hence almost everywhere strongly measurable. The
pulled-back coefficient at `(z, s)` has the same norm as the
determinant-one coefficient at `s`. Under the two measure assumptions the
second projection sends `ν.prod μ` to `μ`, which identifies the two
integrability conditions. The s-finiteness assumption is necessary for
this identification. For a measure that is not s-finite, Mathlib's product
measure is zero.

These are the product-cover versions of the comparisons for one signature
unitary group in `SignatureUnitaryCentralCoverRepresentations`, built on
the coordinate formula `signatureUnitaryCentralCover_apply`.
