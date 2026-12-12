# Generic fibre of the integers in an unramified extension

Let \(K \subseteq L\) be compatible nonarchimedean local fields with
ramification factor one. The map
`unramifiedIntegerGenericEquiv` identifies
\(K \otimes_{\mathcal O_K} \mathcal O_L\) with \(L\) as a \(K\)-algebra.
It sends \(a \otimes b\) to \(a b\), using the given embeddings into \(L\).

The equality of maximal ideals supplied by
`map_maximalIdeal_eq_localRamificationFactor` identifies the image of the
base uniformizer as a uniformizer upstairs. Inverting these respective
uniformizers gives the two fraction fields. The localization pushout
then gives the displayed equivalence.

The auxiliary lemma `localRamificationFactor_eq_one_of_discreteLocalValuation`
deduces the ramification factor from preservation of normalized discrete
valuations. It evaluates preservation at the base uniformizer and compares
the exponents using `normalizedUnitOrder_map_uniformizer`.
