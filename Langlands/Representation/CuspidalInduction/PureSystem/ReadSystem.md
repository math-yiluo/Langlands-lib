# Evaluating a system and testing incident summands

`System.onRestriction` applies the [restriction action](ReadAtoms.md) at
each point. `onRestriction_central` follows from `Sel.central`. To prove
`equivariant`, test the two maps on the atoms spanning the restriction,
using [`Components.span_atoms`](../SimpleTest.lean). Translation carries
an atom to an atom. By [`copies_conjugate`](Exchange.lean#L12) the classes
correspond under conjugation, so both actions are identity on the two
copies or both vanish there.

For $x$ in the closure of the cell of $y$, local constancy on the cell
and `Geometry.nearby` imply that $K(y,b)$ fixes $x$. Thus `face_central`
uses [`Central.enlarge`](../Central.lean#L61) to obtain centrality at the
larger group. `face_range` tests inclusion on its atoms by
[`atom_test`](../Subfactors.lean#L25) and applies the system face axiom
through `Sel.up_atom_iff`. Mutual inclusion and uniqueness of central
projections give `onRestriction_constant` on cells. At $s<b$ this allows
[`central_at_incident`](../Purify.lean#L18) to give `incident_central`,
centrality of the old action at $y$ for $K(x,s)$.

For any simple $K(x,s)$-class choose an ambient copy by
[`simultaneous_copies`](Tests.lean#L43) applied twice to the same class.
Transport a given constituent map along the copy isomorphism. Both the
[`incidentSel`](Criterion.md) test and selection of that constituent now
equate to containment of the copy in the same range. This proves
`incident_iff` for **each** simple constituent. Existence of one
constituent yields `incident_all`, the equivalent universal test.
The ambient representation here serves only to compare the two class
tests.
