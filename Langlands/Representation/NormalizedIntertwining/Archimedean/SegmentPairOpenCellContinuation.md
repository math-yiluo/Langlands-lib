# Open-cell continuation with the segment boundary factors

For block lengths \(r+1\) and \(t+1\) with \(t\le r\), `SegmentPairOpenCellContinuationStatement` treats real and complex determinant-character sections at center parameters \((0,-u)\). The hypotheses specify joint smoothness in real matrix coordinates, holomorphic parameter dependence at fixed group arguments, and the parabolic covariance with the two half-modulus twists.

The leading character is smooth on invertible matrices because its scalar formula is smooth on nonzero determinants. The real and complex determinant measures give the Haar hypotheses in `twoBlockDeterminantSection`. The determinant weight identities then give absolute convergence on the initial half-plane and identify the entire normalization with `segmentPairRegularizer`.

The proof uses the compact test reduction in Olshanskii, *Intertwining operators for principal nondegenerate series of representations of the group GL(n, C)*, §5.5, formula (5.1), with the boundary product from Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, p. 625.
