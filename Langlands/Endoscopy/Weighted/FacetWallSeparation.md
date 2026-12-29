# Segments and separating walls of a rational apartment

This module derives criteria for `Transport.SameAlcove` and `Separates` from
the definitions in `FacetIwahoriHecke`.

For two positions the whole rational segment consists of positions since
the position equations are affine. Its image under a root is the closed
rational interval between the two root values. Thus `separates_rootLevel_iff`
tests whether the level lies strictly between the two values, and
`sameAlcove_iff` asks that the two values lie strictly on the same side of
every wall level. The latter criterion proves transitivity on positions.
The module also records symmetry and the relation to regularity.

For a realized chart `Chart.Realizes.occurs_onGrid` lifts a grade vector
with nonzero root coordinate to a rational lattice vector using
`leading_range`. Nonzero reduction forces equality of its valuation with
the prescribed cut. The single grid of `Chart.Realizes.common_grid`
therefore contains every wall level, by taking the negative of the cut
at depth zero. Each root ranges over a bounded interval along the segment,
which contains only finitely many grid values by the integer floor and
ceiling bounds after scaling. Taking the union over the finite root set
proves `finite_walls_segment` and hence `finite_separating_walls`.
