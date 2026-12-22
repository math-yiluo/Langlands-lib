# Continuous lines for the initial covering kernel

`CoverPeriodModel.HasInitialLines` asks for a bounded operator realizing right
convolution with one kernel and a countable family of continuous lines for that
operator. It uses `ContinuousLineData` from `KPJointCoverLines`, including the
factorization on the continuous subspace, the three outside generator actions,
local rows and the diagonal truncation expansion. This is a condition on the
kernel at the empty word. It does not assert the existence of a spectral transform.

`HasInitialLines.spectralAsymptotic` applies this condition to a family with a
`JointCoverPresentation` and an anti-genuine initial kernel. For compact cutoffs
that eventually contain each point, the result is `SpectralAsymptotic` for the
covering periods multiplied by the word scale and the presentation constant.

The proof uses the finite ordinary quotient volume from
`finite_ordinaryPeriodMeasure`. Compactness gives measurability on the Hausdorff
quotient. The indicators of the complements tend pointwise to zero and are
bounded by one, so dominated convergence gives vanishing mass of the complements
(`cutoff_compl_tendsto`). This argument works without nested cutoffs. The result
then follows from `ContinuousLineData.spectralAsymptotic` with the convolution
identity in the definition.
