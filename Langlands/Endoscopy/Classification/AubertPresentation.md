# Principal comparison from a rational presentation

`PacketTable.GLComparison.RationalPresentation` records how a family of
principal matching rows arises from a single rational norm datum. Its only
constructor uses `MatchingData`, the GL chart of `AubertCoordinates`, an
ordinary chart of the identity subgroup, and the two identifications of
matching on pulled back tests. The resulting rows at the swapped key allow
every rational representative. `RationalPresentation.spec` obtains three
consequences from these inputs. The rows present packet matching, are closed
under all the required representative changes, and permit passage of a
matching pair and the input trace to the original key.

`GLComparison.sharedRows` uses the ordinary charts and constant terms of the
ordered transfer at label zero. For the twisted GL cuts it uses the given
Levi data. Its Levi rows are the restrictions of the ambient rows along
these charts, as in `GLComparison.ofRows`.

`LocalSystem.principal_of_rational` is a conditional reduction to the
incidence and compatibility statements `PrincipalIncidenceStatement` and
`PrincipalCompatibilityStatement`. It transports involutivity through the
GL identification, obtains second countability and unimodularity from the
ordinary charts, and applies the incidence statement with the representative
closure and the chamber hypothesis. The definition by restriction gives
factor descent. The common ordinary charts give the normalization for the
packet duality by `PrincipalExtension.normalized`. Applying compatibility
then gives the distribution comparison. `AubertFamily.principal_of_aubert`
uses the change of matching tests and the first endoscopic character
relation at the original key to obtain the principal comparison on the
actual GL cut trace.

The construction is internal to the packet application of Aubert duality.
It leaves the two statements, the rational presentation, the cut and chamber
geometry, the operator identification and induction formula, and the source
character relation as hypotheses.
