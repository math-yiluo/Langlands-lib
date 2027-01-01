# Source measures on all strong norm rows

`NormGroupDatumStatement` compares the geometric input for principal
transfer in `Tempered.DirectProduct.Geometry` with the norm rows of
`SimultaneousTransfer`. The field is a nonarchimedean local field of
characteristic zero. The chart has the unique geometric class property.
A point of the auxiliary group belongs to the strong locus defined
using abelian geometric stabilizers precisely when its projection is
strong in the sense of `NormData`, which uses regular models.

The resulting equivalence of row indices preserves the auxiliary point
and identifies the rational matching loci. In any topological group
coordinates intertwining the twists, a family presents an `IsClassSystem`
for the matches if and only if it gives `Weighted.MatchingRepresentatives`
for those loci in rational points. Every rational match has an abelian
twisted stabilizer and a closed twisted orbit.

Given a two-sided Haar measure and any complex factors, there is a
`TwistedTransferDatum` with those factors, finite representative systems
and normalized centralizer and quotient measures. A row with no rational
matches has an empty transversal. The input makes no separability
assumption on a matrix norm polynomial.

This is a consequence of the geometric norm conditions and rational
finiteness of `SimultaneousTransfer`. It supplies the orbit hypotheses
of `ChartLinear` and the source datum needed in `SignedGeometricRows`
when continuous matrix coordinates are given. The conclusion concerns
the construction of the rows. Existence of matching tests and the choice
of absolute factors require separate arguments.
