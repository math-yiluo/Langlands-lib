# Positivity of the real multiplier in the Harris rank range

In a signature chart, a real similitude has matrix \(M\) satisfying
\(MJM^\ast=\nu J\) for the diagonal signature matrix \(J\).
If a nonzero vector \(v\) and its image \(M^\ast v\) both have support
in the positive block, evaluation at \(v\) gives
\(\|M^\ast v\|^2=\nu\|v\|^2\). The left side is nonnegative and
\(\|v\|^2>0\). Since the multiplier is a real unit, it is positive.

At a real place other than the distinguished one the whole matrix
has positive signature, so any nonzero vector suffices. At the
distinguished place, rank at least three gives two positive coordinate
vectors. The linear functional that takes the last coordinate of
\(M^\ast v\) has a nonzero kernel vector in their span. This vector
and its image both lie in the positive block.
`CentralSimpleUnitaryData.realMultiplier_positive` carries this
calculation back to the actual points through the real chart, which
preserves the multiplier.

For the signature \((n-1,1)\) at the distinguished place and the
definite signatures at the other real places, see Harris–Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, III.1.
