# The geometric matching locus on a rational Levi row

Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.1,
p. 147, excludes the noncompact case by support. At the start of
the proof in §5.4, p. 152, absence of a diagram at the torsion
part excludes all matches. This module considers the main transferred
sum at the original argument. It does not address the auxiliary
endoscopic sums.

## Geometric equation and support

For `C : GeometricLevi` and a regular row `j`,
`C.matchingLocus j` is the image under the Levi inclusion of the
rational twisted points satisfying `DiagramOrigin.GeometricPair` at
the target of `j`. This test is the torus equation with two geometric
conjugators. It makes sense before choosing any rational diagram.
Equivariance of the Levi chart for left and right multiplication
shows that rational Levi conjugation preserves this set. Every
representative of the indexed row satisfies the test by `P.diagrams`
and `C.pair`. Coverage then gives `locus_subset` for the entire row.

If an ambient conjugate of a point in the geometric locus meets the
unit coset, `CompactOrigin.of_mem` gives compactness in the ambient
realization. The two charts have a common positive power in the
rational Levi. Applying `diagramCompactness` to that power gives
compactness of the target. Thus `misses_of_noncompact` excludes all
ambient conjugates of every point in the geometric locus.
`zero_of_noncompact` places each original evaluation in `offUnitSpan`,
uses its vanishing on the unit and applies the comparison obtained
from `unitSpan` and `movingOrder`. This proves that each main integral
and hence their weighted sum vanish.

## Absence of a diagram

There are two versions of `empty_of_no_diagram`. Both use the given
commuting Jordan decomposition. For `GeometricLevi`, assume the
diagram existence statement, a pinning, a fixed regular direction
and the two centralizer tests of `RegularDiagramFibre`. The geometric
class theorem transfers the twisted test to every matching point.
The empty-case implication of `DiagramExistenceStatement` now rules
out each rational geometric pair. For `DiagramLevi` the indexed
pairs already have frames. `DiagramRemovalStatement` suffices since
any representative would give a diagram at the torsion part.

In both cases the indexed locus is empty. Membership of every
representative rules out any representative, and a nonzero coefficient
would give a pair in the locus. Hence the coefficient row and the
transferred sum are zero.

## Recovering the row model

`DiagramLevi.rowModel_iff` uses both diagram statements under the
same pinning, direction and regularity assumptions. It characterizes
`DiagramRowModel` by equality with the geometric locus, equivalence
of the coefficient diagram test with the geometric equation, and the
rational description of the neutral subgroup at each such point.
In the forward direction one obtains a frame from a geometric pair
and then applies the converse in the row model. To prove the reverse
inclusion of loci, conjugate a solution back to its index, apply the
diagram test there and use closure of the row under conjugation.
In the reverse direction inclusion in the indexed locus gives a
representative by coverage. Injectivity of the Levi inclusion yields
the required conjugation already in Levi coordinates. Closure follows
from the geometric equation.
