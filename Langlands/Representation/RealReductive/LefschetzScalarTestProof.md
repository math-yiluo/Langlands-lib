# Proof of the Lefschetz trace identity for scalar infinitesimal characters

`lefschetzScalarTest` uses finite-dimensionality to intersect the coefficient
Casimir spectrum with the range of Casimir evaluations of infinitesimal
characters. Each point of this finite set has a normalized multiplier by
hypothesis. `casimirMultiplierInterpolation` supplies one multiplier of the
given radius normalized on the whole set.

For each scalar infinitesimal character, `lefschetzDensityTraceComparison`
shows that the integrated twisted trace is the compact trace multiplied by the
transform at the character's Casimir value. At points in the coefficient
spectrum the transform is one. Outside the spectrum,
`lefschetzCasimirVanishing` makes the common value of the compact trace and
twisted Euler–Poincaré number zero.
