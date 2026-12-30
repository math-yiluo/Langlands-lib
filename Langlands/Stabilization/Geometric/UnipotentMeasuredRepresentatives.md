# Measured arguments and rational transversals

For the regular stable sum of Arthur, *A stable trace formula I*, §1, p. 21, (1.6), the lifts used to measure the terms must be compatible with the rational representatives used in the transfer relation of §4, p. 64. This module supplies the conjugating elements needed for that comparison.

`FactorChoice.OverPoint` fixes a point of the multiple group over the given set of places. Each chosen measured argument must lie in its local geometric class before dividing by the central torus. This implies pairwise coherence and is unchanged on replacing the point by a geometrically conjugate one. If the point belongs to an orbit of the given stable class, all infinite places are included and the measured indices cover the regular points, `overPoint_exists` constructs such a choice. It first finds a geometric representative of each projected factor and then chooses a measured index with exactly that argument.

For a local transversal based at the fixed point, `OverPoint.rational` compares the measured argument to the representative in the same factor. Both are geometrically conjugate to the fixed point, so freeness of central translations in `same_factor_iff` eliminates any central shift. `OverPoint.finiteClasses` applies this argument to all projected factors at a finite place. At infinity `OverPoint.jointClasses` uses `transversalEquiv` on the selected patterns and applies the argument separately at each place. Its range is the full product transversal `InfiniteData.representatives`, including when the archimedean test is a joint function.

These results compare points and indices. Transport of quotient measures and transfer of tests require separate arguments.
