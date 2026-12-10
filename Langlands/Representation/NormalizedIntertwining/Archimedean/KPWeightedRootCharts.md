# Weighted compact charts for Kazhdan–Patterson roots

For a root at a real or complex place, the flat kernel evaluated at a right
translate over the standard compact subgroup is a scalar weight times the
section evaluated in a lifted compact chart. The place, coordinate pair,
unipotent lifts, and Weyl lift are the data of `KPRealAngleMellin` or
`KPComplexPolarMellin`. Each theorem uses the inducing law and the specified
complex power for the character on the lifted positive coroot. The complex
theorem also uses continuity of the section.

The real chart takes the inverse cotangent angle `cotangentAngle`. The
complex chart uses `polarMellinAngleCoordinates`, the measurable map given
by the arcsine of the radial reciprocal and the principal argument.
The continuous complex polar amplitude agrees with its formula on the
positive-radius open angular strip. On the closure of that strip, the
continuous kernel pulled back to polar variables still agrees with the
weighted continuous amplitude. This includes the origin and the principal
argument endpoint. `ComplexPolarAngleLift` then expresses the amplitude
using a lift of the globally smooth signed angle chart.

Both chart projections and weights are independent of the section. The
weights are those of `RankOneJetIntegralContinuations` at the parameters
`kpRealRankOneParameter` and `kpComplexRankOneParameter`, respectively.
