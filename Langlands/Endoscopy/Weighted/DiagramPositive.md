# Positive coordinates for the diagram enlargements

For the comparison of Mœglin–Waldspurger I.6.3(13), `AllPositive`
collects the positive embeddings on the support of the induced
parameters together with the positive [outside representatives](DiagramOrientation.md).
`allPlace` forgets the choice of copy on an asymmetric orbit.
`allGeom` and `allDual` give [positive coordinates](PositiveCoordinates.md)
for the simultaneous geometric and dual enlargements. The final two
lemmas identify the signs on this common index set with the inversions
of the diagram, using the projection of the Weil element on the dual side.

On the support, `unorderedEquiv` and `parametersEquiv` apply the
[positive restriction equivalences](OrbitQuotientDefect.md) row by row.
The resulting actions use `insideBack`, the positive representative of
the preimage. `insideNeg` tests whether that preimage is negative.

For `geomPositive` the coroot has multiplicity $n_i$ and the root is
the norm root. The proof expands the [coroot product](DiagramCorootPullback.md),
restricts each row to its positive embeddings and applies the geometric
norm defect formula. Only inversions contribute, each with an inverse
unit. The quotient defect gives the inverse root value at the transported
point on these same inversions. For `dualPositive` the
[parameter defects](ParameterSequences.md) give direct evaluations on
inversions since the section keeps the negative entries. Accordingly
the cocharacter is the inverse of the dual norm root cocharacter and
the character is the inverse of the dual coroot evaluation raised to
$n_i$. The general inverse signs in the two action formulas then cancel.
