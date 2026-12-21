# Terminal sign of the ordinary degree-two comparison

In the ordinary two-dimensional case of AGIKMS §5.4, the sign of the
twisted Aubert comparison can be read off from the degree of the last
quotient. `GLComparison.PlaneExtensions` requires degree two, the ordinary
pinned action in the GL chart and identity extensions on both standard
representations.

Under these conditions `GLComparison.detects_plane` takes a support with
two blocks and a nonzero intertwiner from the last quotient to the target.
It proves `GLComparison.Detects (-1)` for the cut complex.

The input equivalence carries the input operator to the old extension.
Injectivity thus makes this operator the identity. By `GLComplex.plane_op`,
the signed operator fixes every chain vector. Surjectivity of the
projection to the last quotient gives a vector on which its composite
with the intertwiner is nonzero. The target extension fixes the image.
The quotient lies in degree $2-1=1$, so the factor in the comparison is
$(-1)^1(-1)=1$, as required.
