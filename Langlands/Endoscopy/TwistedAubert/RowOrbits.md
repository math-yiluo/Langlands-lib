# Reflected rows and signed placements

This module implements the assignment of signs and noncentral row pairs in the fixed matrix count of AGIKMS §4.3, pp. 86–87. It works at a prescribed pair of block shapes \(B,C\).

`ColumnOrbits` labels the source blocks by pairs of equal size and by singleton orbits. `RowOrbits` labels the target blocks by pairs of equal size and at most one middle row. The label `none` denotes the middle, while `some (j,b)` denotes side \(b\) in pair \(j\). An injection allows the middle row to be absent.

`ColumnOrbits.extend` sends each chosen column to the row in its placement, its partner to the reflected row and every singleton to the middle. This is the unique equivariant extension. Summing over the two members of each pair proves `mass_pair`. A pair assigned away from the middle contributes its size once to each side. Thus `Balanced` checks just one side of each pair. The reflected size and the total number of coordinates force all the other row sums.

Conversely the prescribed row sums guarantee that all used labels have a preimage in the row shape, since source block sizes are positive. This recovers a row assignment even when the middle label is absent. Every noncentral row receives a column by positivity of its size. The two constructions are inverse by injectivity of the row labeling and uniqueness of extension.

`fixedPlacements` combines this equivalence with `RowAssignment.fixedCells` for coordinate permutations inducing the given block actions. Its source consists of fixed Weyl double cosets with full source intersection, and its target consists of signed placements satisfying the row sizes.
