# The original parabolic and its Levi in the matching construction

Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.2, p. 148, identifies the parabolic in the barred group arising
from \(P_0\) and its standard Levi. The geometric comparison carries
the connected Levi centralizer to this Levi. The diagram is fixed
on p. 147.

`DiagramOriginalDirection.CentralizerData.OriginalFace` records the
corresponding assertion for a rational lower face `N`. Under the
geometric ambient isomorphism, the preimage of the base change of the
parabolic of `N.cochar` is the base change of \(P_0\cap G_\eta\).
The preimage of the base change of the Levi is the base change of
the image of `V.i`, the inclusion of the connected Levi centralizer.
These equalities are of subgroup functors. The structure includes
the geometric isomorphism from the lower Levi to the connected Levi
centralizer, its inner Galois discrepancies and the commuting square
with the two inclusions.

`originalFace` allows a change of defining cocharacter that leaves
both its geometric parabolic and centralizer unchanged. The chosen
cocharacter of `N` lifts its geometric direction. Base change for
dynamic parabolics and centralizers therefore reduces both claims
to the given face equalities. Transporting the original direction
through the ambient comparison and taking preimages through this
isomorphism recovers the original dynamic subgroups. `V.intersection`
and `V.original` identify these subgroups. The isomorphism of Levi
factors comes from two representatives of the same centralizer.
The inner discrepancy for the restricted inclusion gives that of
the isomorphism by cancellation.

`matching` uses `DiagramUnramifiedCoordinatesStatement` and
`DiagramMatchingConstructionStatement` as hypotheses. Its other
inputs include the regular row, an integral Jordan representative,
the unramified diagram, the original direction, the compatible
centralizer root data, the original Borel and the ambient cover
with its root and lattice identifications. The original restriction
gives the rational direction. `DiagramParabolicMatching.position`
projects it to the cover while preserving both geometric subgroups.
The resulting ambient comparison supplies the comparisons required
by the matching construction. For this position the conclusion
provides matching data and `OriginalFace` for **every** realization
of its lower face. Thus a further choice of integral alignment at
the same position preserves the subgroup identifications.
