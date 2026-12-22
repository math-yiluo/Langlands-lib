# Mass of the weighted contour kernels at dyadic scales

`HeightIntervalChart.HasDyadicMass` requires integrability for every integer
$n\ge 1$ and an $L^1$ bound $B n^{k-1}$ with a common nonnegative constant
on a chart with $k$ intervals. The volume is that of the Euclidean model of
the centre plane.

`DatumGramContour.HasPoleSegments.dyadicMass` proves this bound for each
weighted kernel on the singleton chart of $b>1$ blocks. The real centre is
$(1+2^{-n})r$. The hypotheses give regular segments and a polynomial bound
with explicit reciprocal pole factors. Each retained pair must have real
gap at least one at $r$, and those starting away from the distinguished
index must have gap at least two. The weight comes from a smooth compactly
supported test function.

The argument combines the strip estimate `laplaceWeight_strip` with the
relative coordinates of `GeneralLinearResidualRelativeCoordinates`.
`laplaceWeight_dilated_decay` places the whole family of dilated centres
on a fixed segment, using an arbitrary unit direction for the zero centre.
The norm of the plane parameter grows at most linearly in the Euclidean
variable, uniformly in the dilation. `relativeMajorant_poles` bounds the
reciprocal product by the relative majorant times a polynomial of degree
$2(b-1)$. Taking the decay order to be that degree plus the numerator
growth order leaves a constant times the majorant. The regular endpoints
give integrability, and `relativeMajorant_bound` gives the stated integral
estimate by comparison. This is a derived estimate on the regular planes.
