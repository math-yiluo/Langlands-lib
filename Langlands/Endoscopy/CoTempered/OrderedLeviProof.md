# The paired identity from the ordered cuts

`orderedLevi` proves `OrderedLeviStatement`. For every representative $s$,
apply `orderedResidual` to the chosen cuts with their geometry and the
given ECR2 relation. Keep its `ProductECR` conclusion. Its component and
transfer assertions furnish a `LeviCycles.Residual` on the regular orbits
of those very cuts. Inserting this into `Orbital` gives `LeviCycles.Formula`
without changing either factor in the product orbital identities.

Take any descent from the specified sources. The equality of the twists
with the source automorphisms gives the prescribed signed action and
involutivity. At split O(0) the row forces the shift to be the identity,
so `leviEndpoint` applies directly.

Otherwise `LeviFactors.countRes` makes the residual group second
countable, so its Haar measure is regular. Outside even orthogonal type,
the shift is again the identity. In even orthogonal type the tempered
case uses `residualSpectrum`, the given packet action and the character
and involution of the index-two presentation. For the assigned row,
`swapDeterminant` transports the action and supplies the required
component rule for its shift.

The residual packet is multiplicity free. In the tempered case this is
assumed. In the assigned case pull two occurrences with equal labels back
along the occurrence bijection. Injectivity of the duality identifies
their original labels, and `old_simple`, applied to multiplicity one on
the original tempered row, identifies the original occurrences. So the
two occurrences coincide, and occurrences with equal labels have equal
pairings. With the component rule, this lets `leviCycles` give the
product identity. Keeping the unpaired data unchanged completes
`ArthurPresentation`.
