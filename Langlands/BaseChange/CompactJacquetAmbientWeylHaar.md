# Compatible ambient Haar measures for a Levi slope chamber

Fix a slope chamber, an ambient regular semisimple element in its Levi,
and the ambient Weyl torus given by its centralizer. In
`CompactJacquetAmbientWeylHaarStatement`, the two-sided Levi centralizer
Haar measure is assumed to map to the product of the given sigma-finite
block torus measures. The ambient group carries a given left Haar
measure.

The map `leviCentralizerToTorus` takes a centralizing tuple to its block
diagonal image. Its pushforward is the ambient torus Haar measure.
The ambient group is unimodular, so `compatibleMeasureExists` supplies
the compatible quotient measure. Local compactness and second
countability give sigma finiteness of the quotient measure and of the
restriction of torus Haar measure to the regular locus.

The ambient conjugation charts have the local pushforward identities
from `ordinaryWeylHaarLocalPushforwards`. The ambient torus chart into
the block product, composed with `leviCentralizerToTorus`, is the given
Levi centralizer chart. Thus `compactJacquetTorusMeasure` identifies the
regular torus measure on the chamber with the restricted product of
regular block torus measures.

This is the measure comparison for Clozel's contracting Levi chamber
in *The fundamental lemma for stable base change*, §2.1, pp. 259–262.
The block product and pushforward statements follow from the
centralizer equivalences and ordinary Weyl integration.
