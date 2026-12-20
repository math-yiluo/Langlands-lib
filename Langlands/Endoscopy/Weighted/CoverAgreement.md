# Standard measures before passage to the cover

In Waldspurger, *Le lemme fondamental pondéré tordu*, §4.4, p. 144,
the stabilizer measure of the original regular Lie element is chosen
first and transported by conjugation. The measure on the covering torus
is then obtained using the Lie algebra decomposition (1). This module
implements the first choice and proves compatibility for different
original elements that lead to the same label on the cover.

`RationalLie.CompactUnit` requires that the measure of a largest compact
subgroup be one. This specific choice agrees with the convention on
individual classes in `LieSumData.Measures.Standard`. The largest compact
subgroup is intrinsic. Its image under a topological group isomorphism is
again largest, by applying the inverse to compact subgroups. Consequently
`CompactUnit.map` gives the same normalization for the transported measure.

For `RegularTorus.exists_orbit`, let $T$ represent the full centralizer.
The common norm kernel in $T(F)$ is compact by `torusNormKernelCompactness`,
open by `isOpen_rationalCommonNormKernel`, and contains all compact
subgroups by `compactSubgroup_le_rationalCommonNormKernel`. Normalize Haar
measure there and push it along the isomorphism from `stabilizerStatement`.
Commutativity gives right invariance. The ambient measure is the integral
model Haar measure and `quotient_exists` supplies the compatible quotient
measure. `ClassChart.exists_standard` inserts these measures in any chart
with the given regular element and lifting data.

For two representatives $a,b$ with the same projected vector, the
isomorphism `OrbitChart.equiv` sends $t$ to $b(a^{-1}ta)b^{-1}$.
By `measurePreserving_of_largestCompact` this preserves the standard
stabilizer measures. Pushing both into the original group by their
respective conjugations now gives identical measures, as proved in
`OrbitChart.volume_eq`. Under `CoverLieProjectionStatement`, `chart_point`
identifies the projected vector with the image of the label. Thus
`ClassChart.agrees_of_standard` proves `ClassChart.Agrees` simultaneously
for all twists and representatives. No comparison with a measure on the
cover is used to establish this equality. The conclusion supplies the
agreement hypothesis of `original_expansion` and leaves the normalization
on the covering group to the exponential comparison there.
