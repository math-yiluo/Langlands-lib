# Right translates of a two-block periodization

`HasBlockSwapSectionHeckeScalar` requires a weighted finite sum of right translates of the twisted inducing section to act by the standard Hecke scalar of the two-block eigenvalue list throughout a sufficiently far right half-plane. The translates and their weights are inputs. This condition does not identify a particular double coset or prove the local scalar computation.

For an automorphic section in the standard family, the shifted Eisenstein majorants and regularity on the two-block line give a compact-height majorant at every sufficiently large real shift. The packet representation on any such line also proves left rational invariance of the periodization.

`blockSwapProfilePeriodization_difference` chooses a shift beyond both thresholds. On the vertical line through it, `heightProfileEval_twoBlockProfileDifference` gives multiplication of the spectral coefficient by the difference of the moving Hecke scalar and a fixed comparison scalar. Applying `compactHeightWavePacket_difference` and the packet representation proves pointwise that the periodization of this profile equals the weighted translate sum of the original periodization minus its fixed scalar multiple. This argument uses no equality of block ranks.
