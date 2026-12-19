# Detecting linear convolution powers over a totally complex field

`KPArchRadial.archLinearKernel` is the smooth compact kernel underlying
`archLinearPower` in rank $r+1$ at any index $j$. This construction packages
the radial tensor for use in the linear infinite operator. Smoothness follows
from `ComplexPlace.linearPower_input` and the product rule for archimedean
smooth functions. By `archLinearPower_scaled`, a nonzero multiple of the
function is the convolution of $j+1$ copies of the initial test. Its compact
support therefore follows from compact support for positive convolution
powers. `HasArchPowerFactors.realizesKernel` identifies the kernel pointwise
with the tensor of the prescribed infinite factors.

`DetectsKPSourceByRadialSquares.linearPowers` proves `KPTraceLinearPowers`
for this sequence whenever the radii detect the source in the sense of
`DetectsKPSourceByRadialSquares`. Such radii exist for a spherical source by
`exists_detecting_radialSquares` in `KPFixedCentreRadialTrace`. The power
identity is the one for the underlying tensor. For nonvanishing, identify the
kernel at index one with the detecting kernel by equality of functions. If
$T_j$ denotes the integrated action of the kernel at index $j$, the identity
`IsScaledPowerFamily.integrated_mul` gives $T_0^2=aT_1$ with $a>0$. Vanishing
of $T_0$ would imply $T_1=0$, contrary to the nonzero trace at index one.
