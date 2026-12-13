# The constant term and kernel of the exceptional residue

`kpExceptionalGlobalKernelKFinite` proves the comparison at the exceptional points of
Kazhdan and Patterson, *Metaplectic forms*, §II.1, p. 114 and the proof of
Theorem II.2.1, p. 118. The section set consists of the Eisenstein sections
finite under the archimedean compact subgroup. Write \(\theta\) for the
Eisenstein residue and \(\widetilde I\) for the normalized long intertwining
limit. Both use Tate's normalization of the completed functions. Multiplying
both by \(\pi^{-r_2 r(r-1)/2}\), with \(r_2\) the number of complex places,
converts to the normalization on p. 114 and preserves the kernels.

The proof adapts the arguments of `kpExceptionalConstantTermIdentityKFinite`
and `kpExceptionalGlobalKernelKFiniteReduction` to the two estimates needed
here. The first and fourth clauses of `kpExceptionalUniformBounds` give
continuity and rational invariance on the continuation domain and local
uniform holomorphy of the normalized family near zero for a given residue.
This suffices to pass the normalized limit through the Borel constant term.

`kpExceptionalLongIntertwiningLimitKFinite` constructs the long limit using
`kpNormalizedIntertwiningHolomorphyKFinite`. To identify it, restrict to a
common dense domain where the continued Weyl sum of
`kpContinuedConstantTermKFinite` holds and every completed function is
analytic at the shifted and unshifted arguments. The covolume-one measure
is unique. Each Weyl term divided by its inversion factors has a limit
by normalized intertwining holomorphy and the analytic reciprocals at the
shifted arguments. Each permutation other than the long one misses a
simple inversion, whose reciprocal factor vanishes at zero. The long
intertwiner in the sum agrees with the prescribed continuation by equality
in the dominant chamber and meromorphic uniqueness. Thus
`kpExceptionalBorelConstantTermLimit` gives \((\theta f)_B = \widetilde I f\).

`kpExceptionalResidueKFiniteStatement_of_inputs` combines
`kpEisensteinLimitEquivarianceKFinite`, `kpExceptionalConstantTermHolomorphyKFinite`
and `kpEisensteinConstantTermPrincipleKFinite`. Its equivariance conclusion
transfers to the long limit by translating the constant-term identity
whenever both \(f\) and its translate belong to the section set.

Taking the constant term sends zero to zero, so \(\ker\theta\) is contained
in \(\ker\widetilde I\). For the reverse inclusion,
`kpEisensteinLocalRegularizationKFinite` provides a regularization near zero.
`kpExceptionalResidueJetExpansion` expresses \(\theta f\) as a finite linear combination of line
jets of this regularization. If \(\widetilde I f=0\), the corresponding sum
of their constant terms vanishes. Applying
`kpEisensteinConstantTermDetectionKFinite` to this sum gives \(\theta f=0\).
