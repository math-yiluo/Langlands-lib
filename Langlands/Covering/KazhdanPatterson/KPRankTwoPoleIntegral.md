# Integrating paired poles over the basis and the real line

`lineSum` sums the integrals of a family of complex functions in the real
spectral coordinate. For a `SeriesIntegrable` family this sum converges
absolutely. The lemmas on `SeriesIntegrable` convert between the extended
norm integral and the summable real norm integrals, allow subtraction and
bounded measurable multipliers, and justify the corresponding linearity
identities for `lineSum`.

`IsPoleNumerator.paired` gives absolute integrability of the paired poles at
each nonnegative radius when the two families satisfy `IsPoleNumerator` and
have equal values at zero. Subtracting each point value times a Gaussian
leaves the integrable divided differences of `IsPoleNumerator.remainder`.
The subtracted terms combine into a Gaussian times `poleKernel`, which is
bounded for each fixed radius by the integral of the interval indicator.
The decomposition holds away from zero, hence almost everywhere.

`IsPoleNumerator.tendsto_lineSum` specializes the weighted pole limit to the
empty word. The limit is the sum of the common values at zero. The argument
uses no uniform bound on the kernels as the radius grows.
