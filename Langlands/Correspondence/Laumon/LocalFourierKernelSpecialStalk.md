# The special stalk of a local Fourier kernel

This is the support calculation for the specialization triangles of the local
kernels in Laumon (1987), Définition (2.4.2.3) and Proposition (2.5.3.1),
printed pp. 163 and 165–167.

`disjoint_range_localFourierInclusion_closedPoint` uses the projection to the
target trait for the phases `(0,∞′)` and `(∞,∞′)` and the source trait for
`(∞,0′)`. The open carrying the kernel projects into the basic open of the
uniformizer, while the closed pair projects to the point given by the residue
map. The residue of the uniformizer is zero.

`isZero_localFourierKernel_specialStalk` composes the strict point, the special
fibre inclusion, and the strict-chart projection. This composite factors
through the rational closed pair. Pullback along it kills the outer extension
by zero because its image misses the open. The composition isomorphisms for
derived pullback identify this pullback with the stalk of the special
restriction. `localFourierKernelSpecialStalkIsoZero` takes the resulting
unique isomorphism with the zero complex.
