# Transporting the standard equation between Lie models

The stable subtraction in Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*, Definition 16.5 and Theorem 16.6, equation
(16.1.1), p. 152, uses ordinary inputs at the nodes of the recursion.
`StandardDiagram.Realization.Charts` gives an internal comparison
criterion for this equation at two realizations with the same parameter
space. It applies, for instance, when a barred Levi and a local model
use different indices for classes or for the induced groups.

`weightedRow` is the ordinary row with the specified character. `nodeRow`
is a trivial-character row at the restriction of that same parameter.
Both have scalar one. The comparison data require identifications of the
weighted rows and of the ordinary rows at related nodes, including the
quotient measures and the height vertices in `RowIdentification`.
`Identification.value_eq` sums the individual term identities along the
bijection of classes. For the identical realization `Charts.refl` uses
the trivial conjugation, identity maps and zero vertex translations.

The relation on the two towers must match proper parameters and their
indices recursively. `Charts.stable_eq` applies `StableTower.transport`
with multiplier one to the equal ordinary sums. Finally, `Charts.equation`
uses the prescribed bijection of elliptic lifts, compatibility of its
roots with the tower relation, and equality of the Levi and ambient
indices to reindex the outer sum. It pulls the standard equation back
from the second realization to the first at any regular parameter. No
comparison of already stabilized values is assumed.
