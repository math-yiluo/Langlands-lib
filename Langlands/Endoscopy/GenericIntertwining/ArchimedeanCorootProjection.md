# Projecting absolute cocharacters to the split part of a coarse wall

The shift of a restricted weight can be read from a refined split
matrix, including when the original cocharacter lies outside the
coarse split centre.

## Outer projection

Suppose the matrix of a cocharacter \(\alpha\) is \(X+Y\), with \(X\)
in the inner split part and \(Y\) in the coarse split part. The trace
pairing of \(X\) with the coarse split part vanishes by the Lie algebra
description of the zero Levi. Pairing \(Y\) against the matrix of a
central cocharacter \(y\), with the diagonal trace normalization, thus
gives \(e\langle\alpha,y\rangle\).

`SplitMatrices.Spans.shift_outer` sums these pairings with coefficients
from a lift of the coarse parameter \(\nu\). The resulting identity is
\[
 e\,\operatorname{shift}_e(\nu)(\operatorname{restrict}_C\alpha)
   =\nu(Y).
\]
For a supported restriction of degree \(d\), `PinnedPath.outer_axis`
compares this equality with the spectral axis formula at the base
label. Testing all real linear functionals gives
\(Y=ed\,H\), where \(H\) is the spectral axis at the direction of the
restriction. `projected_coroot` obtains the decomposition by the
refinement equivalence whenever \(\alpha\) lies in the fine split
centre.

## Radial coordinates

`PinnedPath.ComplexRadial` specifies the determinant of each coordinate
block at \(\exp(t)\) as the exponential of \(t\) times the fine
parameter on the corresponding coordinate matrix.
`complexRadial_eval` extends the identity to `rootValue` by writing a
lattice element as an integral combination of the axes and using the
additivity of the spectral shift on the full split centre.

For a single crossing of the coarse pinned path,
`complexCoordinates_of_radial` applies these results to each crossed
line with \(e=2\). The fine parameter on the split Lie algebra has
inner component \(x\) and zero outer component. Its value on a
decomposed coroot is therefore \(x(X)\).
`complex_matches_of_radial` applies `complex_matches_of_diagonal`
with these coordinates and with both the axis and the graded blocks
from the coarse spectrum. It retains the triangular comparison of the
two Weil parameters and the compatibility of the lifts.
