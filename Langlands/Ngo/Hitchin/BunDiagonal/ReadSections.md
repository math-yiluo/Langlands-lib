# Sections in coordinates

Fix a product square `G` for an affine parameter with ring $R$, and an affine,
locally finitely presented morphism $Y\to G.Z$. On each affine open $U$ of
$X$, take the functions on the preimage of $U$ in $Y$. `chart` gives these
functions the structure map from $R\otimes_k\Gamma(U,\mathcal O_X)$ by
composing the product identification with pullback. The first map is an
isomorphism, and the second has finite presentation by the local condition.
For a smaller affine open the restriction square is a pushout by affine
base change, applied to the identity square and transported through the
product identifications. On a separated $X$ the intersections of the cover
charts are affine, so these squares supply `overlaps`.

For a change of affine parameter with ring map $R\to C$, `read` pulls back
functions by a morphism over $X$ and expresses them in product coordinates.
It commutes with restriction and with further change of parameter. Applying
a linear functional on $C$ gives a `Projection` by linearity over the curve
coordinates. For a section, the composite to `G.Z` is the given parameter
change, which gives the structure map identity of `Change.point`.
`Change.compatible` follows by uniqueness of restriction in both pushout
squares for each intersection.
