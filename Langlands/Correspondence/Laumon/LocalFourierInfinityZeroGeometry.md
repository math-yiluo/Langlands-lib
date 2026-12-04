# Cartesian squares of the infinity-to-zero Fourier chart

`isPullback_localFourierGlobalChartMap` expresses the map from the product
of end traits to the arithmetic global chart of each phase as a base
change of the map from the source end trait to the source projective
line. The latter is weakly étale, so the former is weakly étale as well.
The opens and their coordinates are the ones in Laumon (1987),
Lemme (2.4.2.1), printed p. 162.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

`isPullback_localFourierInfinityZeroPlaneMap` uses the two affine
chart squares in `FourierEndChartPullbacks`. Pasting and cancellation
identify the open with the punctured source trait times the target
trait. The map on the open has source coordinate \(1/t\) and target
coordinate \(t'\), since the branch of the target trait has \(a=0\).

`LocalFourierInfinityZeroGeometryStatement` collects the two results used
later: weak étaleness of the chart maps of every phase, and the Cartesian
square of the infinity-to-zero affine open over the affine Fourier plane.
`localFourierInfinityZeroGeometry` proves it from
`weaklyEtale_localFourierGlobalChartMap` and
`isPullback_localFourierInfinityZeroPlaneMap`.
