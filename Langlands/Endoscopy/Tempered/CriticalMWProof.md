# Specializing the adelic formula at the repeated block

`criticalMW` takes `U.Conclusion` from `U.from_formula`. Its spectral identity and comparison feed `U.at_parameters`, which fixes the expansion before any simple sites are chosen. The count of a repeated entry is greater than one and bounded by the cardinality of the assembled multiset.

At a simple site the subgroup and the twisting element are unchanged. The proof constructs the new coefficient data with the old projection, centre models and maps, using the datum's cocycle condition. The equalities in `Coefficients` identify the resulting weight with Arthur's coefficient. `criticalTwist` supplies the nonempty twisted fibre and existence of a barred group.

Fix the test. Intersect the cofinal regularity condition with the eventual test assertion of `AtParameters`. This gives a level, a restriction and a display with nonzero pairs. Regularity gives the discrete block hypothesis on that display. Since the parameter is nonsimple, `ProperOnly` at this same restriction gives both the comparison and vanishing of the main trace. `levelComparison` combines them with the regular and elliptic regroupings to construct the signed expansion. The expansion carries the common-value identities of `Y`. In `twistedBalance`, the sigma input identifies the two weights, so the difference is a multiple of `Y.value f - Y.value f`. This cancellation and `Y₀.comparison` give balance.

The mathematical sources for the specialization are listed in `CriticalMWStatement`.
