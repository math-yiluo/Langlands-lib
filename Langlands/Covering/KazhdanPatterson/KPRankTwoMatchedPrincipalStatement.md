# Detection of both ordinary inducing characters

`KPRankTwoMatchedPrincipalStatement` concerns a nonarchimedean local field
$F$ of characteristic zero containing a primitive $n$th root of unity. In
rank two and determinant twist zero take either orientation of the Hilbert
pairing and a cocycle restricting to the specified torus pairing. Fix local
splitting data, a faithful coefficient character and a Haar measure on
$\mathrm{GL}_2(F)$.

Let $k$ be an anti-genuine cover test and $f$ an ordinary test satisfying
`KPStarOrbitalMatch` with $k$. Let $I(\chi_0,\chi_1)$ be the normalized
ordinary principal series of two characters with open kernels. If its trace
on $f$ is nonzero, then both $\chi_0$ and $\chi_1$ are trivial on
$\mu_n(F)$.

The assertion is about the full induction, allowing reducibility. In the
reducible case, vanishing of the trace of the full induction can express
cancellation between its constituents. This internal criterion comes from
the regular star calculation in `rankTwoLinearPrincipal_transform` and
integration over the power fibres in `PowerTransfer.integral_transfer`.
