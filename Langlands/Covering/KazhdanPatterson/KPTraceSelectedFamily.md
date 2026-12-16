# Varying all selected finite factors

For a finite set $S_0$ of finite places, `SelectedScales` records two positive
real multipliers at a place in $S_0$. For every comparison pair there with
`HasEllipticSupport`, scaling the linear function and using the scaled
coefficient projection on the cover must give `SelectedTest`. The flags are
equality with the two specified places, and the centre measures used for the
comparison pair can differ from those used by the adelic tensor.

`RealizesTensor.exists_selectedScales` makes this choice simultaneously on
$S_0$ when the local scalar characters are the idele restrictions and the
cover topologies agree via the specified equivalences. The comparison with
a splitting determines the topology by the quotient map property. Continuity
of the scalar character follows by factoring a single-place inclusion through
the product integral away from that place. The realization identifies the
two restrictions on the centres, so `exists_selectedTest` applies at each
place. The choices are independent of the varying comparison pairs.

`replaceFinite` substitutes a family on $S_0$ into a family on all places.
`SelectedScales.fill` assumes both distinguished places belong to $S_0$,
scaled unramified factors away from $S_0$ at finite places, and local tests,
matching and the two regularity hypotheses at infinity. Substituting the
scaled factors gives `SelectedTensor` for every elliptically supported
family. Indeed, membership in $S_0$ reduces the finite conditions to the
ones in `SelectedScales`, and the other local tests remain unchanged.
These constructions serve to vary the test functions in the comparison
of Flicker–Kazhdan, §20, with fixed normalizations.
