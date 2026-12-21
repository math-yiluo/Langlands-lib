# Using the local theorem in the reverse product

This module gives the implication from Theorem 1.12.7 to the trace comparison of §8.8.8 in Ngô, *Le lemme fondamental pour les algèbres de Lie*, with explicit hypotheses on the products. It then uses [purity and trace detection](PureTrace.md) for the arithmetic grading in Theorem 8.8.2.

## Places of a product

A [paired place](PlaceFactor.md) in a reverse product allows a general base scheme for the simultaneous twist. To apply the [local theorem](FundamentalLemma.md) one must exhibit a formal disc, an integral parameter and two pinned models with the specified characteristic maps.

For a `LocalPair` over a formal disc, `PlaceModels` supplies the integral stabilizer models, the two Picard presentations, the extension data and the neutral kernel conditions for two bounded torus models. `LocalPair.toPlace` uses the local pair's original orbit representatives and attaches these counting data. A place `IsPinned` if it is in the image of this construction. Its `Matches` assertion then follows by evaluating `NonstandardStatement` at the given local pair. No compatibility of the auxiliary lattices across the two sides is needed for this evaluation.

## Comparing arithmetic gradings

For two bounded constructible complexes on a separated finite type scheme over a finite field, `PinnedProductsAt` requires stable stalk realizations at a finite point and [reverse products](ReverseTrace.md) for every positive extension degree of its residue field. These products include the comparison of neutral quotient groups. Every contributing place must be pinned as above. There is no local equality in the product hypothesis.

Given `NonstandardStatement`, apply it at each place of these products. `PinnedProductsAt.localComparison` supplies the hypotheses for the reverse trace calculation. If the products exist at all finite points, `arithmeticTrace_eq_of_nonstandard` gives equality of trace functions over every finite extension. Under purity of the perverse factors with the same starting weight and integer linear independence of arithmetic simple trace families, `gradedComparison_of_nonstandard` obtains common semisimplifications in each perverse degree. The two gradings are compared without a relative shift or Tate twist.

The local theorem is used as a premise here. The arithmetic stable complexes, their product realizations on the anisotropic base, purity and trace independence still require geometric or cohomological arguments for application to the Hitchin fibration.
