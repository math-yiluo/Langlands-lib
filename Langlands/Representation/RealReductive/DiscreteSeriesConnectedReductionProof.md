# Reduction of the discrete-series criterion to a connected semisimple group

The norm-one group's own norm-one subgroup is the whole norm-one group.
The inclusion of the nested subgroup is therefore an open embedding.
Pulling back the ambient Haar measure along it recovers the measure
supplied by `discreteSeriesSliceReduction`, since that measure has the
ambient Haar measure as its pushforward.

For each irreducible representation, `discreteSeriesHilbertCoefficients`
replaces the \(K\)-finite test on the nested subgroup by the full Hilbert
coefficient test on the norm-one group. The identity component has compact
centre by `zeroGroupIdentityComponentCompactCentre`, so the central-product
hypothesis applies. `compactCentreDerivedSquareIntegrable` supplies the
compatible Haar measure and the existence equivalence on the derived group.
The semisimple criterion and `CompactCentreDerivedProduct.hasCompactCartan_iff`
give the criterion on the identity component. The finite-index and norm-one
equivalences then give the criterion on the original group.

The infinitesimal-character clause is
`discreteSeriesInfinitesimalCharacterReduction` applied to
`irreducibleAdmissibleCharacters`.

The semisimple criterion is the form of Harish-Chandra (1966), §39,
Theorem 13, printed p. 90, stated for a connected linear semisimple
group with finite centre. The compact central product is the one used
in Borel–Wallach (2000), II.5.4, printed p. 41.
