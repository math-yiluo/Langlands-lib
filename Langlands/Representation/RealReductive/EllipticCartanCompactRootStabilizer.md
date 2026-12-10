# Compact root stabilizers on an elliptic Cartan

`HasNegativeRhoCoverWeylStabilizer` asks whether a Cartan normalizer element
has imaginary signature −1 and fixes a character under the Weyl translate.
Its negation is the stabilizer condition in
`DiscreteSeriesCartanOccurrenceStatement`.

`re_apply_cartanZeroToCartan_eq_zero_of_isRhoCoverDifferential` derives
purely imaginary values on the intersection of the Cartan with the zero Lie
algebra. The half sum of roots has zero real part on an elliptic Cartan.
The continuous character descended to the compact Cartan subgroup has
bounded modulus. On a real line in the zero Cartan its modulus is the real
exponential of the real part of the differential. Boundedness forces that
real part to vanish.

`exists_negative_rhoCoverWeylStabilizer_of_compactRoot` constructs the
stabilizer when the pairing with a compact root vanishes. The pairing gives
the imaginary part on the coroot, which lies in the zero Cartan. The preceding
result gives the real part, so the differential is invariant under the root
reflection. `CompactCartanReflectionWeylAction` supplies a normalizer
representative of imaginary signature −1. Each point of the cover factors
as a lifted coroot exponential times a point over the root-character kernel.
Invariance of the differential gives invariance of the character on the
exponential factor, and the Weyl lift fixes the kernel factor itself.
Multiplicativity then gives invariance on the entire cover.
