# A detecting pair with orbital matching at infinity

`KPTraceCoverData.HasDetectingOrbitalPair` collects three conditions used
together in `exists_normalizedProductsOfKind` for the orbital case. Each
infinite pair is a continuous compactly supported local test with the inverse
coefficient law on the cover. The tensors after central averaging match in
the sense of `HasOrbitalInfiniteStarMatching`. The ordinary infinite part
also satisfies `HasKPDetectingInfinity`, so every sufficiently large finite
set admits a detecting choice of finite tests with that same infinite part.
Only the infinite entries of the pair enter these conditions.

`HasDetectingOrbitalPair.eventually_data` intersects three eventual properties
of finite sets ordered by inclusion. For a source spherical at infinity with
irreducible metic local witnesses, `eventually_tameTargetsOutside` supplies
the outside targets. Tensor realization gives restricted averages and thus
outside spherical units for the standard tail. The source detection condition
supplies the third property. The ordinary central character is trivial on the
positive split factor by the source's split-centre condition, and compatibility
of the characters comes from tensor realization.

Over a totally complex field, `RealizesRestrictedTensor.exists_detectingOrbitalPair`
uses a realization with nonzero ordinary denominator and central measures
satisfying `HasArchCentreMeasures`. For a spherical source with the prescribed
ordinary central character, `exists_archPowerFactors_sourceTrace` gives radii
with nonzero trace at convolution index one. `HasArchPowerFactors.extend`
adjoins those factors to the standard finite tails. `localTest` supplies
continuity and compact support, `averagedMatch` gives matching, and
`RealizesRestrictedTensor.detectingInfinity` converts the nonzero trace into
the required detection. The conclusion retains the radii and the power
identities for use with other finite factors.
