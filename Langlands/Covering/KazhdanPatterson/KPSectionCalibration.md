# Calibrating a finite place with radial powers

`kpSectionCalibration_of_archPowerFactors` applies the split period criterion
of `KPSectionPeriodDetection` over a totally complex number field. Suppose
$x^n$ is regular elliptic, the local functions satisfy `kpTraceTensorFactors`,
and the archimedean factors are radial powers with the radii
`kpSectionDetectionRadius n x`. At every finite place except the one to
be calibrated, assume `KPSectionDetectsAt` for the linear factor at $x$.
This means that it is nonzero there and that the ratio of its value on
any conjugate to its initial value is real and nonnegative. In particular,
`kpSectionDetectsAt_of_constant` applies when all nonzero values on the
class are equal.

At the chosen finite place the proof replaces the linear function by
the indicator of the left coset of the integral subgroup containing the
local image of $x$. It is continuous and compactly supported. This
one change preserves the cofinite conditions for a restricted tensor.
Finite places see a trivial split scalar. At the complex places the
radius exceeds the detection bound by one, so each linear convolution
power is positive at the required matrix and nonnegative everywhere by
`KPArchComplexPositivity`. Thus the modified tensor satisfies the global
detection condition for every power index, and the period is nonzero.
