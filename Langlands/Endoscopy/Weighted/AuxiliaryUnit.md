# Standard auxiliary comparison for blocks with constant heights

This module gives the endoscopic calculation for the regular auxiliary
places of Halleck-Dubé, Lemma 16.17 and Corollary 16.18, pp. 155–157.
It starts with the local height and mass formulas. Proving them for
orbital integrals at a regular place is a separate local question.

For the bottom Levi the lift quotient has one class. Its induced roots
are exactly the base subsystem $S$, since the translating element is
trivial on the coroots of the Levi. Thus the two fixed-centre indices
in the coefficient agree and the coefficient is one. There are no
proper elliptic children of $S$, as they would have strictly fewer
roots while still containing $S$. Hence `evaluate_bot` returns the
ordinary value on $S$ for any input table.

`baseTable` gives $z$ on $S$ and zero on every other subsystem.
Since $S$ is admitted at the bottom, uniqueness of the admitting
Levi excludes it at all other Levis. The input table there vanishes
on every admitted node. Reconstructing from zero shows that all the
corresponding stable terms vanish. This proves `evaluate_baseTable`.

On each induced interval `nodeAt_eq_base` identifies the faces on
which this table takes the base value. Hence `comparisonOfBase`
gives the auxiliary comparison whenever all systems have the same
nonzero value $z$ at the bottom and vanish elsewhere.
`comparisonOfConstant` obtains these conditions from `UnitBlocks`
when all heights agree across chambers almost everywhere on the
support of each density and every block has mass $z$.
`comparisonPoint` applies the calculation to the one-point blocks
of any common nonzero mass.
