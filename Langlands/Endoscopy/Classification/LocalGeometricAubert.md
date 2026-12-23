# Two co-tempered transfers on one geometric family

`LocalSystem.GeometricData` collects the local inputs to a conditional
application of AGIKMS, Theorem 5.4.1, and the character part of
Theorem 1.10.5(1). Fix a point system `L`, a co-tempered parameter
$\psi$ for $G$ and a place `P`. The table is the one for the extension
of $G$. Its family `U` runs through the standard degree of $G$.

The sign input uses geometric operators over the ground field of `P`.
These operators also supply the models in the ordered cuts. They use a
connected chart, the trivial endpoint, or a positive-degree orthogonal
extension chart as appropriate. The field models used for the sign also
enter the endoscopic comparison. Its inputs include the common twist,
Weil choices, exchange of the two $\mathrm{SL}_2$ factors, and the ordered
rows for each component representative. The principal comparison uses the
GL complex over the extension in `P`, with Jacquet and induction inputs,
compatibility of measures and matching, and detection of the last trace
with the specified $\beta$ factor. Both cut comparisons use `L.row`.

The application takes `PrincipalReductionStatement` and
`OrderedAubertStatement` as hypotheses. It also requires `U.Assigned`,
which identifies the constructed packets with the table packets up to
renumbering of occurrences, throughout the family. The module does not
construct these inputs.

## The common packet

`of_hypothesis511` obtains the two tempered character relations at the
exchanged parameter from Hypothesis 5.1.1 using `LocalSystem.boundary`.
`SignInput.star_virtual` gives the sign at the Arthur element and the
virtual character comparison for the same duality. The principal
reduction and the identifications of the GL keys yield the virtual
principal identity. Detection normalizes it. `endoscopic_of_ordered`
uses the catalog and swap label results to give both closure under the
chosen twisted factors and the virtual ordered product.

`localAubert` now applies to those two comparisons. `Conclusion` records
the prescribed pairing on every representative, multiplicity freedom
and both character relations on the same packet. It includes the
relations in the row and point conventions and the two virtual identities
in the point convention. `localIndex` converts the packet formulas.
`pointPrincipal_iff` and `pointEndoscopic_iff` convert the virtual
formulas, using the correction for the trivial even orthogonal group
and the tensor ratio for the ordered product.

## Induction ranges

`of_hypothesis1104` uses Hypothesis 1.10.4 for all parameters in smaller
degree and for tempered parameters of $G$. The supplement supplies
the tempered subset condition through the current degree and the
tempered point character relations at every other index of equal degree.
Only these other indices need an additional endpoint assumption for
conversion to rows.

`of_early` instead applies the simultaneous induction argument of
`LocalSystem.boundary`. Lower-degree conclusions and the restricted and
tempered steps at every index of the current degree give Hypothesis 5.1.1
directly. This use of the boundary needs no further point conversions.
