# Exponent transfer to full even orthogonal matrix groups

`ClassicalTits.Even.FullSystem.exponent` proves
[`ExponentStatement`](EvenExponentStatement.md). The proof applies
`CoTempered.componentTransfer` twice over the same p-adic field, taking
both the base and the coefficient field to be $F$. In particular the
finite-dimensional extension and module topology are those of $F$ over
itself. The given topology equality identifies the local-field data used
for real determinant twists with the topology of the matrix groups.

The first application uses `system`, with the standard parabolics,
positive cuts and component coordinates from `EvenSystem`. The second
uses `allSystem`, whose coordinates on a maximal proper conjugate are
transported from a standard maximal proper member as in `EvenConjugates`.
Each application takes the connected charts for that particular family.
Both use the open special orthogonal subgroup of the full matrix group.

The transfer detects an occurrence on a simple subquotient of restriction.
For nonnegativity, `TemperedRestriction` supplies the connected exponent
criterion on this subquotient. For reflection, `AubertRestriction` supplies
a connected dual in the target restriction. Opposition gives the partner
cut on which to reflect the exponent, and the component comparison lifts
the occurrence to the full target. These arguments use the GL coordinate
of the intersection Levi even when the connected parabolic is nonmaximal.
