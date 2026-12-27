# The upper pinned cover in the parabolic construction

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
p. 148, takes the parabolic of the connected centralizer determined by the
original parabolic. The simply connected groups enter the comparison in
§5.3, pp. 150–151. `DiagramParabolicCover` records a pinned realization of
the upper derived cover for this construction. Its root datum can differ
from the datum `L.E` used to write the diagram. The equivalence `κ` goes
from `L.E` to the pinned datum, so the forward map on cocharacters is
`κ.coweightEquiv.symm`.

The inputs include the actual cover with its root indices and compatibility
with the two bases, the folding identities, positivity for the inherited
Borel and preservation of the original base by the twist. Each ambient
representative of the table has indivisible restriction and the indicated
minimal period.

`rootCover` constructs `DiagramRootCover` from these inputs and the signed
root test for the connected centralizer. It composes the index equivalences
and transports the first cover's root and coroot formulas along `κ`.
The other coroot formula is the one for `L.secondCover` transported by
`L.C.h`. For each representative the character of the orbit sum exists by
`DiagramAmbientRegular.existsUnique_norm`. The period identity for a lift
of its double follows from `DiagramAmbient.double_period`, and
`DiagramRootCover.multipliable` detects a double exactly when the row
differs from `.typeOne`. This includes both type two rows and `.typeThree`.
In the last row the indivisible representative is a type two summand of
the type three root, as in [DiagramRootScale](DiagramRootScale.md).
`ofRoots` combines this table with the pinned data
to give a `DiagramParabolicLift`.

Over a characteristic-zero nonarchimedean local field, `lift` starts with
an unramified diagram, reference coordinates inducing the prescribed
projection and `DiagramReferenceRegular` at the group points. It chooses
the coordinate comparison and its differential and uses the centralizer
part of `DiagramReferenceRegular.regular` to supply the signed root test.
The construction does not require an additional chart for the orbit sums.
