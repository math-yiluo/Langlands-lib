# The finite selected kernel in local root coordinates

`KPFiniteSelectedLocalIntegralStatement` compares a selected finite-place
factor of an adelic integral for a simple reflection with the corresponding
integral in the Hilbert completion. The scalar functions satisfy the
compatibility of `KPFinitePlaceIntertwiningIntegralComparison`, which absorbs
the one-place height into the transported scalar value.

The simple reflection has one inversion coordinate.
`kpFiniteSelectedLocalKernel_eq` uses `kpInversionLift_simpleSwap` to
identify the canonical lift of that coordinate with the upper power lift.
The function in the selected coordinate is therefore the local function
composed with the inverse completion equivalence. Continuity of the local
function implies measurability of the selected kernel. Transporting the
measure along the same equivalence preserves integrability and the value
of the integral.

`kpFiniteSelectedHaar` is the pushforward to the Hilbert completion.
The additive equivalence preserves the Haar property and sends the ring of
integers to the local ring of integers. In particular, volume one is
preserved under this coordinate change.
