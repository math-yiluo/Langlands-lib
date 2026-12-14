# Kernel identities on finite Hermitian rectangles

`planeRectangleTest T K U φ` multiplies the real Schwartz function `φ` by
the indicator of the finite rectangle $T\times K\times U$. Here $U$ is
an additive subgroup. The definition makes sense even for sets that are
not open.

For compact $U$, `framePhaseIntegral_planeRectangle` factors each nonzero
frequency integral with measurable $T,K$ into a constant, an integral on
$T$ and the integral of `finitePlaneCharacter` on $K\times U$. The same
additive Haar measure is used for all three finite variables. Uniqueness
of Haar measure absorbs the change of normalization into the constant
along with the real integral. The factorization follows from the orthogonal
sum in `framePair` and the product integral formula. By
`norm_integral_character_cutoff` from `HermitianFiniteCutoff`, replacing
$K=U$ by a measurable subset only decreases the norm.

`IsFrameKernelLimit.integral_planeRectangle` extends the argument of
`IsFrameKernelLimit.integral_middle` in `HermitianMiddleTest` to a separate
compact open $T$. It assumes compact open $U$, compact $K\subseteq U$,
compact support of $φ$, summability on compact open tests and invertibility
of nonzero rational levels. Approximate $K$ inside $U$ by compact open sets.
For each approximation `integral_of_summable` gives the kernel identity.
The test with $K=U$ dominates the tests in absolute value and its absolute
phase integrals dominate their Fourier series term by term. Dominated
convergence thus gives integrability and the identity on the compact set.
