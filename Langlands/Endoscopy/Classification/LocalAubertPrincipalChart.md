# Principal coordinates for a factor of an ordered transfer

In the co-tempered comparison of AGIKMS §5.4 (pp. 102–103), the principal
matching used on each endoscopic factor must agree with the normalized
transfer of §1.6 (pp. 21–22) on that factor. This module constructs
`Side.PrincipalChart` of `LocalReferenceImage` from a rational chart
installed in the atlas of `PacketMatching` and a coordinate of a
simultaneous transfer diagram using the same normalized datum.

## Tests in the rational chart

`Datum.ordinaryEquiv` identifies the stable tests for the ordinary
extension with Schwartz–Bruhat functions on the rational group. For an
auxiliary test, the compact set bounding its support after projection
already bounds its support since the projection is the identity.
The inverse is `Rational.test`, using the ordinary central character.
The two maps preserve the underlying functions.

`Datum.AtCoordinate` requires equality of the two test systems and
agreement of the matching objects after transport. The latter identifies
both the regular set and the coefficients of the rows. Transport along
these equalities gives `AtCoordinate.equations`. `Principal.connectedEquiv`
then uses the inverse of pullback along the chart's group isomorphism
to identify the stable tests with tests on the identity subgroup.

## Construction on the installed table

`Atlas.FactorEntry` fixes the principal entry at the actual key and
embedding of the factor. It specifies a stable index for each ordered
reading and compares the two orbital evaluations on characteristic
functions of compact open subsets of the connected group.

For a source test, `FactorEntry.principal` inverts pullback along the
general linear chart. For a target test, it uses `connectedEquiv`, extends
by zero to the full group at the key and transports to the chosen factor.
Returning to the key and restricting recovers exactly the connected test.

`FactorEntry.realizes` looks up the principal entry in the atlas and
applies `Principal.matches_iff` and `Datum.equations_iff`. The chart
pullbacks cancel and the coordinate equality gives the diagram equations.
`FactorEntry.read` proves the ordered readings are evaluations on stable
classes. Both sides are linear on connected tests, so agreement on
indicators suffices by `span_all_indicators`.

Finally `FactorEntry.coordinates` takes a realization of the symmetries
on classes by point automorphisms. It supplies the linear map, its right
inverse and the target restriction identity of
`PrincipalChart.StableCoordinates` for `LocalAubertMeasuredStable`.
Identification of the diagram, the orbital comparisons on indicators
and the point action remain geometric hypotheses.
