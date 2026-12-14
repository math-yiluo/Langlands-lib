# The linear map from compact height profiles to norm-one packets

Fix a one-coordinate real spectral chart and a real shift. `HasCompactHeightMajorant` asks for a summable bound for the norms of the defining Eisenstein terms on each compact set of group points at the real shift. `compactHeightPacketLinear` sends a smooth compact height profile to its shifted wave packet under this hypothesis and continuity of the section.

## Derivation

At each adelic point the Eisenstein series on the vertical line is continuous, by restricting joint continuity to a slice, and bounded, by applying the compact-set majorant to the singleton. The spectral coefficient is integrable by compact-height inversion. Multiplication by the bounded continuous series preserves integrability. The coefficient is evaluation of the linear functional `heightProfileEval` at the shifted frequency. This gives linearity under the integral, with the termwise integrability just proved supplying the hypothesis for additivity.

For countably many parabolic rational cosets the packet is continuous by `continuous_shiftedEisensteinWavePacket`. Assuming rational left invariance, the restriction to representatives of the norm-one rational quotient is measurable by `continuous_normOneRationalRestriction`. Integrability of the diagonal product therefore puts it in $L^2$. `exists_compactHeightPacketL2` assumes these last invariance and integrability conditions for every profile. It composes the pointwise linear map with restriction to representatives and takes the $L^2$ class. The almost everywhere representative formula and `MeasureTheory.L2.inner_def` give the integral of the second packet times the conjugate of the first for every pair of profiles.
