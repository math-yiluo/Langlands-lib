# Kernel identity on compact middle-coordinate tests

`middleFrameTest U K φ` multiplies the real Schwartz test $\varphi$ by the
finite indicator of $U\times K\times U$. Here $U$ is an additive subgroup
of the finite algebra. The kernel identity `IsFrameKernelLimit.integral_middle`
assumes $U$ compact open, $K\subseteq U$ compact, and $\varphi$ compactly
supported. It also assumes that every nonzero rational symmetric level is a
unit and that compact open tests have summable phases. The conclusion gives
integrability against the geometric measure and identifies the integral with
the phase series times the kernel normalization.

For continuous tests with compact support and summable phases,
`IsFrameKernelLimit.integral_of_summable` compares two limits of the same
kernel integrals. The geometric limit is given. The analytic one follows
by integrating the continuous density of `isFrameLevelDensity_of_summable`
against the level approximation and using `frameLevelDensity_origin`.
This applies to the tests for compact open $K$.

For general compact $K$, write it as a countable intersection of opens.
Inside $U$ and the first $n+1$ opens, cover $K$ by finitely many clopens.
Their union is compact open and the indicators eventually agree with the
indicator of $K$ at each point. The full box dominates the tests for both
measures. Dominated convergence applies to the integrals, including each
phase integral since the character has norm one. Finally
`norm_framePhaseIntegral_finite_cutoff` supplies the summable bound by the
absolute full-box coefficients for passage through the series.
