# The co-tempered character stage on a single extension

`LocalSystem.ConstructedCharacters` gives the character part of the
co-tempered stage of AGIKMS §1.10 on the extension constructed in
`LocalAubertExtension`. The initial system `L`, the families `F` through
the standard degree of $G$ and the operator data `R` on the extended
residual supports are fixed before varying the parameter of $G$.

For every co-tempered parameter the result includes the corrected pairing,
both character identities in row and point coordinates, and multiplicity
freedom. It also includes the point versions of the principal and ordered
virtual identities, normalization of the principal distribution, closure
of the chosen twisted factors, and independence of the point product
from the matching pair at a fixed supported test.

`construct_of_hypothesis511` starts with Hypothesis 5.1.1 on `L.row`.
It transports that input to the extended system by `extend_hypothesis511`.
The geometric data for each parameter use a common place, and their
families must coincide with the family installed on the extension.
Compatibility with the original packet is required on the intersection
of the tempered and co-tempered ranges for that extension field.
`assigned_iff` promotes this compatibility to the full assignment.
The proof then applies `GeometricData.of_hypothesis511`, uses detection
in the GL complex for normalization, and equates the two products using
their common value in the second point character relation.

`construct_of_hypothesis1104` takes the packet hypothesis, triviality of
the orthogonal endpoints and the point supplement on the original
system. `pointRanges` converts these to Hypothesis 5.1.1.
`construct_of_early` uses the lower-degree conclusions and the restricted
and tempered stages at the current degree on the original system via
`boundary`. Neither deduction requires an intertwining identity for the
new co-tempered packets.

These are conditional applications of the argument of Theorem 5.4.1
(AGIKMS, pp. 102–103). The geometric realizations, compatibility on the
intersection and the principal and ordered cut reductions remain inputs.
