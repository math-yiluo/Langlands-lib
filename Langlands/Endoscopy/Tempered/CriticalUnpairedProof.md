# The exceptional products on the specified localization

`criticalUnpaired` reads the two lifts using the localization squares and the given row coordinates. The nonregular regime is either a symplectic double or an orthogonal triple.

At the selected place the lifting model, spectral bounds and comparison hypotheses allow the family trace theorem to produce a surjective member map and a model of the expansion. `criticalForms` fixes the determinant reading and component bijection. With the local forms for these choices, `pureTwoPlace` constructs the component forms and both product identities on a common test. The selected regrouping gives the ordinary comparison. The other tests supply `Away`, and `rankOneCover` yields the rank-one block on the actual barred group.

The trace identity and balance give the component equations. Positivity of the datum weight implies finiteness of the outer group. Together with finiteness of the components this gives positivity of the coefficient used to augment the expansion. `exceptionalExpansion` performs the augmentation, and `heckeProductBlocks` extracts the identity from localization of the positive expansion. `exceptionalFamilies` then gives the exceptional Arthur pair on the prescribed component terms.

Finally `criticalForms` transfers genericity and produces the Arthur products. `criticalReadout` reads them as `ArthurTerms`, and the identification of the pair's component terms transports both conclusions to that pair. No step uses a lower bound of two on the number of blocks.
