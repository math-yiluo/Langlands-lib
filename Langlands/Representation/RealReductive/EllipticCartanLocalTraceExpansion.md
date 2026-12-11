# Elliptic Cartan expansion from a local trace density

`identityComponentCartanDensityNumerator` multiplies a density on the
identity component of `⁰G`, pulled back by the projection of the restricted
ρ-cover, by the Weyl denominator.

`exists_identityComponentCartanAlternant_of_localTraceDensity` applies
conjugation invariance of the local trace density to the compact Cartan
formula. The resulting alternant uses the Weyl subgroup represented by
normalizer elements in the identity component. Central translation of the
trace density extends that alternant to all regular lifts above
`B ∩ (⁰G)⁰`.

`exists_weylAlternatingExpansion_of_compactCartan_localTrace_sum` takes
representatives of the components of `⁰G` in the Cartan normalizer. Their
Weyl actions project to inverse conjugations. The comparison with the
ambient character therefore gives the component average, with the
reciprocal of the comparison scalar as its normalization. Central
translation acts by the same scalar on the constituent's density and the
ambient character. The component formula gives the Weyl expansion on the
full ρ-cover with a continuous genuine character.

`exists_weylAlternatingExpansion_of_compactCartan_localTrace_internalSum`
uses the finite internal sum and scalar commutant to select a coordinate
projection whose conjugate compression traces sum to a nonzero multiple
of the ambient trace. Local trace comparison gives the required density
sum. The scalar commutant also supplies the central character used in the
transfer.
