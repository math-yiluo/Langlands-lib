# The last matrix entry of a split orbital conjugate

`harrisSplitBallNormalMatrix` has the split boost on the first and last coordinates and the compact diagonal phases \(u_i\) on the other coordinates. `harrisSplitBallConjugate` conjugates it by the reflection associated with a point of the negative-line ball.

`HarrisSplitOrbitalBallStatement` expresses the last entry as
\[
\cosh t+\sum_i(\cosh t-u_i)|p_i|^2+2i\sinh(t)v
\]
in the normalized transverse coordinates \(p_i=w_i/\sqrt h\) and normalized imaginary coordinate \(v=\operatorname{Im}(w_0)/(2h)\). Expanding the last row and column of the reflection gives the diagonal terms and the imaginary contribution of the two boost entries. The Siegel height identity rewrites their common denominator in the normalized coordinates.
