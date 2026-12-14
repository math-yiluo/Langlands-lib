# Regular base change on the common multiplier chart

`regularSimilitudeFundamentalLemmaOfCore` proves `RegularSimilitudeFundamentalLemmaOfCore` for all four chart universes. It deduces the regular spherical and unit identities in the Kottwitz chart. The mathematical setting is the regular base change comparison for units in R. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986), §4, pp. 249–250, and the similitude group comparison in L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), §6.1, pp. 282–285. The deductions below use the Library's relative data and normalization of the stable orbital sums.

## Applying the relative hypothesis

A factor of the common multiplier chart has a base field, three families of coefficient fields and index types in potentially different universes. The spherical hypothesis uses their common upper universe. `core_on_factor` uses `Copy.small` on the base field and each of the component fields, then `ModelCopy.equivalence` to transport the full cyclic datum. The normalized Satake identity pulls back by `SimilitudeDatumEquiv.normPair`. Applying the hypothesis to this pair and descending by `SimilitudeDatumEquiv.matching` proves matching on the original factor, including transport of the reference Haar measure.

## Returning to the chart

In both cases `UnramifiedExtensionDatum.rank_pos` supplies positive rank. For a spherical pair, `RelativeCM.relative_weighted` gives the normalized weighted identity from the cocharacter pushforward. `RelativeCM.matchingExtensions_of_weighted` uses this identity and the factorwise result to produce matching extensions to the ambient products.

For the units, `RelativeCM.unit_matchingExtensions` uses the indicators of the product levels. Their stable integrals factor, and `unramifiedSimilitudeRegularUnitFundamentalLemma` supplies matching on every factor directly. Thus the separate unit hypothesis in the implication is redundant.

Finally `RelativeCM.regular_of_matchingExtensions` transfers the ambient equality to the prescribed chart representatives and compatible measures via the ordinary and norm fibre comparisons and quotient integration. The sign comparison for commutative regular centralizers converts the unsigned sums to the signed sums in `RegularStableMatching` on the chart.
