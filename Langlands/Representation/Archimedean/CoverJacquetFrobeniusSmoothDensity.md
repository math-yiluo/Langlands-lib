# Smooth density for the Frobenius lift onto full sections

`CoverJacquetEigenquotient.frobeniusFullCompactLift` is the smooth Frobenius
lift followed by restriction to the lifted maximal compact. The target
parabolic pair has zero split part and its covered Levi factor is the whole
group. Covariance therefore determines each target section by its value at
the identity, via the inverse orbit of that value.

Evaluation at the identity carries the compact orbit span of a compact
restriction to the compact orbit span of its Hilbert value. For a finite
orbit span, this value is a compact-finite smooth vector and has a preimage
under `CoverJacquetEigenquotient.frobeniusSectionEvaluation`. The inverse
orbit identity then gives a preimage for the section itself.

The compact representative functions separate points by their uniform
density. Compact averaging gives density of finite orbit spans in the full
derivative topology of the compact picture. Transport through the compact
restriction homeomorphism gives `denseRange_frobeniusSmoothLift`.
`surjective_frobeniusSmoothLift_of_isClosed_range` then follows by taking
the closure of the image.
