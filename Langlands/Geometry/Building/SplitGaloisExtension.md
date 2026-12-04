# Extension to a finite Galois field splitting the centralizer torus

Let `B` be an integer-valued building datum, with maximal split torus `S`.
The map uses a closed torus `T` representing the centralizer of `S`, the
factor `s : S → T`, and a finite Galois extension `K/k` splitting `T`.
The direction `splitReducedDirection` is the composite of cocharacter base
change and inclusion on the reduced translation spaces. On real cocharacter
representatives it is `scalarExtensionDirection K s`. It is injective by
the comparison of the two root kernels.

At the common valuation, the inputs are a split upper apartment for `T_K`,
a coefficient-fixed origin in it, and a lower apartment origin whose value
family is the torus-then-field restriction of the upper origin. Affine
translation gives the same restriction identity at every point of the
affine image. Normalizer equivariance uses the descent of the displacement of
an upper point by a base normalizer element. The element and the point are
both Galois fixed, so the displacement has a representative from `V(S)`.
Restriction carries it to the displacement under the original normalizer.

For separately normalized coefficients, the input upper apartment is at an
integer valuation `vK`. Its origin values are the common upper origin values
multiplied by a positive integer `e`, with infinity preserved. The affine
map uses `e` times the reduced direction. The scaling comparison gives the
normalizer action comparison and identifies each lower root filtration at
`r` with the preimage of the upper torus-restricted filtration at `e r`.

`IntegerValuationBuildingData.splitReducedExtension` passes this affine map
through the actual sharp-fixer quotients. The map is equivariant for the
extension of rational points. It is injective when the source has common
apartments and the upper group is connected reductive with `T_K` maximal
split. The image of the affine chart equals the coefficient-fixed set in the
upper apartment. The fixedness of the origin and pushed-forward
cocharacters gives one inclusion. Descent of fixed apartment differences
gives the other.

The map satisfies `IsGaloisScalarExtension` for these buildings. Any other
map satisfying the condition has an apartment map with the same linear part
and fixed image. Its difference descends to a constant displacement in
`V(S)` modulo the root kernel. Equivariance forces that displacement to be
fixed under all relative root reflections, so all of its root evaluations
vanish. Equality on the chart then gives equality on the two buildings.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §7.9.2 gives the
split-target affine map and its fixed apartment, using one common valuation.
Construction 6.1.21 gives the restriction at Chevalley origins in that
normalization. Proposition 7.6.3 and Remark 7.6.5 give the building
realization underlying the quotient map.
