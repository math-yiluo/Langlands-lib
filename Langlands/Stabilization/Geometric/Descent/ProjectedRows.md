# Cancelling other projected rows

The comparison of (2.11) with the projected stable expansion in James Arthur, *A stable trace formula II. Global descent formulas*, §2, pp. 26–28 motivates this intermediate calculation. It separates the extraction of one label from comparison of the plain and fixed-character coefficients at any other label.

`StableRemainder.mass` is the sum in quotient normalization using plain descendant coefficients. The integral of the corresponding test row is this mass times the projected test evaluation when the derived group is simply connected. `integrates_mass` applies the row integral on each rational stable class and the finite support of the row functions. It sums with a further scalar one, so no test evaluation has to be cancelled. The sum defining mass is a `finsum`. The result makes no finiteness assertion about its scalar summands at a zero evaluation.

`Partition.ProjectedRows` assigns the unassigned extended labels of each translate to a finite list of other projected indices. This list excludes the target. Unused summands vanish, and each assigned group, with the central weight, gives the corresponding test row. A specified set `E` must contain every listed index whose mass is nonzero. `regroup` sums by the fibres of the assignment, including the unused fibre.

For `projectedTests` each of these other rows has zero period. Indeed its mass vanishes or its label lies in `E` and the test kills its evaluation. Finite summation and the vanishing of the other fixed residual summands give `Partition.Cancels`. This uses no descent formula at another projected index.

`CharacterReduction.ProjectedExpansion` requires a single discrete set `E` for a class of tests and, for each test in the class, an admissible translated lift, a partition at the target and the grouping just described. `extract` obtains a lift and a partition with cancellation at a simultaneously separating test. The geometric construction of such expansions and their uniform support are hypotheses here.
