# Continuous density of the extended Hermitian value

The extended space consists of a diagonal Hermitian space over a rational
algebra with involution and a hyperbolic plane. In a basis of the rational
symmetric elements, `planeLevelRow` records the regular traces of the products
of the basis elements with the Hermitian value. It joins the real and finite
coordinates from `traceLevelTuple`. A rational value gives a rational row.
The usual pairing with a frequency row gives `adelicPlanePhase`, by linearity
of the trace and the coordinate expansion of the frequency.

`planeLevelClass` passes to the compact quotient of rows by rational rows.
`planeLevelFunctional` applies `weightedImageFunctional` to this continuous
map and an integrable complex weight. The Fourier series `planeLevelDensity`
uses `characterDensity` for the quotient characters. Its coefficient at zero
is the integral of the weight. At nonzero frequencies, conjugating the
character gives precisely the inverse phase in `planePhaseIntegral`.

Suppose the algebra is a division algebra and these phase integrals are
summable. Then `nonzeroFrequencyEquiv` accounts for every nonzero row, and
`integral_characterDensity` identifies the integral against each continuous
test with the weighted image functional. This is `IsPlaneLevelDensity`.
Applying the continuous linear evaluation map at the origin to the series
and splitting off the zero coefficient proves `planeLevelDensity_origin`.
Its value is `phaseIntegralSeries`.

Finally `integral_weighted_periodization` rewrites `planeKernelIntegral`
as the integral of a compactly supported continuous kernel against the
lifted density. By `IsLevelApproximation.tendsto` these integrals converge
to the density at zero. For a nonempty diagonal block with symmetric unit
coefficients and an involution of the second kind, `summable_planePhaseIntegral`
from `HermitianPlaneSummability` yields this conclusion simultaneously for a
row Schwartz–Bruhat test and its Fourier transform.
