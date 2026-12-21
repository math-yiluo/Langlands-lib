# Selecting a nonzero trace among matched archimedean powers

`HasMatchedSourcePowers` is the conclusion of `KPTraceArchPowersStatement`
for fixed cover data and a fixed ordinary index. For compatible global
characters and their local restrictions it gives powers with matching
central averages at infinity, for prescribed central Haar measures.
`hasMatchedSourcePowers_of_archPowers` specializes the general statement.
For a spherical source `hasMatchedSourcePowers_of_double` needs this
property only in degree two when the field has a real place. Indeed
`exists_complexMatchedPowers` handles totally complex fields and
`exists_degreeOneMatchedPowers` handles degree one. In higher degree
than two the primitive root of unity rules out real places.

`eventually_orbitalProducts_of_powers` applies this property to the fixed
central sector. Under the finite place, measure and source hypotheses of
`eventually_orbitalProducts`, the same conclusion about products of local
traces holds over any number field admitting the indicated powers. The
coefficients may depend on the finite set. They work for all regular
power tests with an elliptic power factor on that set away from the
fixed supercuspidal place.

The argument uses `exists_placeTensor` with the prescribed central
characters. `PlaceCharacters.restrictions` identifies the local characters
with those of `RealizesRestrictedTensor`. For the ordinary kernels $g_j$,
`KPTraceLinearPowers.values` gives traces $s q_k$ at indices $j=2k+1$,
with $s>0$ and $q_1\ne0$. Take $j=3$. The matching, smoothness and
convolution conditions hold at this same index. `detectingInfinity`
converts the nonzero trace to source detection. Thus
`HasDetectingOrbitalPair.eventually_data` applies with this one choice at
infinity on all sufficiently large finite sets. As in
`KPFixedCentreOrbitalArch`, the supercuspidal component supplies the fixed
selecting pair. Reinsert that place into each set after deleting it and
apply `exists_orbitalProducts`.
