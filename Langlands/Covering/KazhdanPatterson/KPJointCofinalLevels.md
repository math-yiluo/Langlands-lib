# Smoothing estimates on a cofinal family of finite levels

For compact open subgroups $U\leq L$ of the finite adelic cover, write $E_L$
for `finiteLevelOperator`, the action of the normalized indicator of $L$ on
the entire quotient Hilbert space. `finiteLevelOperator_mul_of_le` proves
$E_L E_U=E_L$ using `integratedActionConvolution` and the Hecke algebra
identity `normalizedIndicator_mul_of_ge`.

The averaged operator at level $L$ is $E_L T P$ with $P$ the genuine discrete
projection. Thus $E_L T P=E_L(E_U T P)$. The Hilbert–Schmidt ideal property
gives `jointLevelAverage_of_le` without assuming commutation between $T$
and either average.

`CoverPeriodModel.HasCofinalSquares` asks that for each compact open $L$ and
smooth compactly supported archimedean factor there be some compact open
$U\leq L$ and a finite exceptional set with tame complement such that the
associated `jointLevelGenuine` test at $U$ satisfies `HasSquareBound`. Both
choices may depend on the test. The square condition includes continuous
line data and an eventual upper bound for the real part of the full period
minus the continuous main term.

For a projection measure and compact cutoffs eventually containing every point,
`HasCofinalSquares.smoothLevelBounds` derives `HasSmoothLevelBounds`.
The finite-volume cutoff lemma `cutoff_compl_tendsto` gives the required tail
limit. `HasSquareBound.levelAverage` gives the Hilbert–Schmidt estimate at
$U$, and the operator identity above transfers it to $L$.
