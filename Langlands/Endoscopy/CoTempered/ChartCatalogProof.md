# Comparing block characters at every index

`chartCatalog` proves `ChartCatalogStatement`. It applies `chartCatalogOf`
to `starCatalog`, the proof of `StarCatalogStatement` in the module
`Langlands.Endoscopy.CoTempered.StarCatalogProof`. The rest of the page
describes `chartCatalogOf`, which derives `ChartCatalogStatement` from
`StarCatalogStatement`.

## Recognition, independence, stability and good types

`CommonGround` gives `GroundCompatible`. Two Weil elements at keys have the
same ground image exactly when their common Weil coordinates agree: by
`CommonGround` both coordinates have values `base` of the ground images in
the local Weil group, and `base` is injective. `StarCatalogStatement` then gives
recognition of labels across keys (`BlockTraceCatalog`) and linear
independence at the base key.

For linear independence at an arbitrary index, evaluate a putative dependence
on the inverse images of the base Weil elements. The change-of-basis trace
formula of `BlockModels` gives a dependence at the base key with the same
coefficients. The same formula and `CommonGround` show that the traces do not
change on enlargement. For good types one orders the two degrees and applies
the rank-change sign rule in that direction.

## Conjugate self-duality

For a fixed label under conjugate duality, pull the common matrices back
along the Weil group isomorphism. In the unitary case the element chosen
to define the family conjugation maps outside the Weil subgroup by
surjectivity onto that subgroup and injectivity of the ground map. It
thus differs from the chosen lift by a subgroup element. The two conjugation
actions agree up to inner conjugation, which does not change traces.
In the other families both actions are trivial.

The fixed-label character formula therefore identifies the character of the
conjugate representation with that of the dual. The common representation
is semisimple by `completeReducibility`. Precomposing with an isomorphism
does not change the image algebra, and duality preserves semisimplicity.
Character rigidity gives an isomorphism to the dual and hence a
nondegenerate invariant pairing, as in the character argument of
`ResidualDualityProof`. Pull the pairing back through the basis change in
`BlockModels.compare`, then apply `conjugateDualityPairing`.
