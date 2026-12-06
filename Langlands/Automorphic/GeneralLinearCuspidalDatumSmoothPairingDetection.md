# Cuspidal-datum pairing detection for smooth inputs

`GeneralLinearCuspidalDatumSmoothPairingDetectionStatement` concerns a
continuous rationally invariant, adelically smooth function on
\(\mathrm{GL}_n(\mathbb A_F)\) with one height-growth exponent for all its
archimedean derivative words. Assume its block constant term is cuspidal along
the block parabolic and that the unfolded pairings with smooth compact-profile
cuspidal-datum sections are integrable and zero. Then the block constant term
vanishes almost everywhere on the norm-one group.

The constant term preserves smoothness and the common growth exponent by
`adelicConstantTermDirectionalGrowth`. Its covariance gives the left invariance
on the parabolic quotient. The growth estimate for the empty derivative word
also gives moderate growth. Continuous pairing separation therefore gives
vanishing of every pure block-coefficient pairing on the relative Iwasawa
slices. These Levi slices are square-integrable by `adelicCuspidalLeviSliceLp`,
so `generalLinearBlockLeviPairingDetection` transfers their vanishing to
norm-one Haar measure.
