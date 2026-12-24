# Smooth angular coordinates on the real elliptic torus

Let \(d\) be a nonsquare real number. The norm-one torus in Kaletha's
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37,
pp. 74–75, is a circle in complex coordinates. This module identifies
its test space with the smooth functions used in finite torus Fourier
analysis.

`realTorusCircle d` is an isomorphism of topological groups from `Torus d`
to `Unit → Circle`, a product with a single factor. The chosen real algebra
isomorphism `complexCoordinates d` takes algebra norm to complex norm
squared. It therefore maps norm-one elements into the circle and its
inverse takes each circle element to a norm-one unit. The coordinate map
is continuous by linearity in finite dimension. Compactness gives
continuity of the inverse.

`mem_torusTests_iff_smooth_circle` states that \(g\) belongs to
`RealSheets.torusTests d` exactly when the function transported to the
circle by this isomorphism satisfies `IsSmoothFiniteTorusFunction`.
In one direction, the smooth ambient function in the two real coordinates
is composed with the linear coordinate change and \(t\mapsto e^{it}\).

Conversely fix a point with circle coordinate \(a\). On the open set
where \(w/a\) avoids the nonpositive real axis, the angle
\[
    \arg(w/a)+\arg(a)
\]
is smooth in the ambient complex coordinate \(w\). The first summand is
the imaginary part of a smooth logarithm and the second is constant.
Exponentiating this angle recovers \(w\) on the circle. Composing with
the smooth periodic function gives the required local ambient extension
around each point. `mem_tests_iff_local` gives membership in the test space,
with compact support automatic on the torus.
