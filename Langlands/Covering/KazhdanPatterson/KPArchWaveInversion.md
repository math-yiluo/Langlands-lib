# Abel inversion in one archimedean factor

Fix a place chart and use the height, diagonal section and compact probability of
`KPArchRadial` and `KPArchWaveAverage`. For a smooth compact test on the full
infinite group, `leftAverage` averages its left translates by the compact group
of that one factor. The function `abel` is the height density of this average
multiplied by $e^{t/2}$. The factor is the square root of the modulus in
`kpHeightSection`. The definition integrates out the other places with the
chosen Haar measure on the full group.

The compact average is continuous by parameter integration. Its support is
contained in the product of the compact subgroup and the closed support of
the test. Applying `continuous_kpHeightDensity` with a constant family and
bounding the new support by the height image gives `abel_regular`.

For `abel_integral`, test the density against a continuous weight. The
pushforward identity of `KPHeightDensity`, two Fubini exchanges on compact
supports and left invariance of Haar move the compact action onto the weight.
Using the Fourier character for that weight gives `fourier_abel`. In particular,
`integral_sphericalTransform_correlation` gives the integrability needed for
Fourier inversion on a correlation. Evaluation at zero then gives
`abel_correlation_zero`, identifying the single-place spectral mass with the
height-zero value. These are internal consequences of the height and spherical
transform formulas.
