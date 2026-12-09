# The obtuse chamber inequalities at retained cuts

For a refinement of a block shape over a nondiscrete nonarchimedean local field, `compactJacquetObtuseRefinement` expresses the coarse obtuse chamber tests in the determinant orders of a flattened Levi point. A cut retained by the coarse shape requires a positive weighted centered slope sum of the fine blocks to its left.

The determinant of each coarse diagonal block is the product of its fine block determinants. Taking orders preserves the total mean slope and makes each coarse weighted centered contribution the sum of its fine contributions. At a retained cut the coarse and fine left coordinate intervals agree. Reindexing by `BlockShape.flattenBlockEquiv` therefore identifies the two prefix sums. This gives the retained-cut test used in `CompactJacquetChamberCancellation`.
