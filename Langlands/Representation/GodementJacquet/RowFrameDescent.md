# Smooth descent to row frames

`rowFrameDescent` constructs a complex-valued test family on the lower rows of a square matrix. It starts with a family on the invertible matrices whose value depends only on the lower rows and multiplies its descended value by a smooth cutoff supported among the full-rank row frames. The test family is jointly real smooth, holomorphic in its complex parameter, and supported in the same compact set for every parameter.

The proof uses the smooth local completions from `rowFrameCoordinates` on the full-rank locus. Fiber equality identifies the value from any completion with the value from a local smooth completion. At a frame outside the full-rank locus, the cutoff and the test both vanish on the open complement of the cutoff's support.

This is the descent and extension step in the passage from sections on the general linear group to compactly supported tests on rectangular matrices in Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5, formula (5.1), pp. 252–254. The proof uses real smooth local completions for both real and complex matrices.
