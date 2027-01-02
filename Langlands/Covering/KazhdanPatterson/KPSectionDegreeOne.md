# Pure archimedean matching in degree one

For a cover of degree one in rank $r+1$ with $r>0$, and under
`KPMezoAssumptionOne`, `KPTraceCoverData.degreeOne_sectionKernelPair`
proves `C.SectionKernelPair hr h1 g g` for every `KPArchPureKernel g`.
The ordinary kernel also satisfies `kpPowerNormalizedKernel 1 g = g`,
since the power Jacobian in `kpInfinitePowerScale` is one. This gives the
archimedean matching input to `SectionKernelPair.mixed_of_limit` in this case.
It supplies no assertion about the spectral limit in that theorem.

`kpSectionArchFamily` extends the tensor factors by zero at finite places.
Those entries are unused in `KPSectionInfiniteSlices`. The identity
`kpSectionArchFamily_prod` identifies their infinite product with the ordinary
kernel in completion coordinates.

For the covered family compose these functions with projection. Projection
sends the first power lift of the split scalar to the scalar itself, so the
translated test still factors through projection. Applying `degreeOne_placeMatch`
from `KPTraceDegreeOneMatchedPowers` to the translated ordinary test proves
`degreeOne_infiniteSlices`. The group of first roots of unity is trivial,
which gives both the coefficient transformation rule and the unit coefficient
in `kpArchTensor`. Finally `projection_traceInfiniteMap` identifies each
matrix coordinate of the lift with the corresponding ordinary coordinate.
This proves `degreeOne_archTensor` and yields the two required product formulas.
