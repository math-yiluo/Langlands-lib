# Cyclic norms under a change of similitude coordinates

`SimilitudeDatumEquiv` consists of coordinate isomorphisms on the base and upper models with equal cyclic degrees, intertwining the generators on the multiplier algebras and the extension of coefficients. `ModelCopy.equivalence` constructs such an equivalence from the copied datum to the original.

The generator acts on the first factor of the coefficient tensor product. Tensor induction therefore gives compatibility of the actions from the scalar and extension identities. Applied entrywise, these identities compare ambient extension and action. In positive rank injectivity of the underlying matrix map gives the corresponding identities on similitudes. `orderedNorm_hom` then carries the ordered norm to the ordered norm.

To compare norm fibres, the multiplier identity for an ordered norm identifies `IsNormOf` with stable conjugacy upstairs between the extended element and the ordered norm. The scalar map is injective by evaluation at any extension factor. The stable conjugacy comparison of `SimilitudeCoordinateEquiv` now gives `isNormOf` in both directions.

This is the naturality of the norm and associated elements in Kottwitz (1986), §4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285, derived from the matrix and tensor descriptions in `UnramifiedSimilitude`.
