# Rank-one orbital limits for tests depending on a parameter

The module `HarrisShelstadRankOneOrbitalLimit` proves the rank-one limits for
one fixed Lipschitz test \(f\) on \(\mathbb R\times\mathbb C\) with compact
support. The trace-normalized integrals over the two elliptic sheets through
\((\pm t\sqrt2,|t|)\), minus the integral over the split orbit through
\((0,t)\), tend to \(-2\pi f(0,0)\). The trace-normalized definite integral
through \((0,t)\) tends to \(2\pi f(0,0)\). The limits are taken as \(t\)
tends to \(0\) from above. The trace normalization contributes a factor
\(1/t\), and the individual indefinite terms can grow at that rate. The
definite orbital integral is bounded by \(2\pi\sup_p\lVert f(p)\rVert\) for
all \(t>0\). A limit for each test separately does not give a limit when the
test moves with \(t\). The estimates below give the joint limits for varying
tests.

`tendsto_rankOneOrbitalLimit_family` works along any filter on an index set,
with a parameter \(\tau_i\) that tends to \(0\) from above. Its tests
\(f_i\) are continuous and compactly supported and converge to an
\(L\)-Lipschitz compactly supported test \(f_0\). They all vanish when the
axial coordinate lies outside a fixed interval \([-R,R]\). For every
\(\eta>0\), eventually \(f_i-f_0\) is \(\eta\)-Lipschitz and bounded in norm
by \(\eta\). Then the signed elliptic-minus-split sum of \(f_i\) at
\(\tau_i\) tends to \(-2\pi f_0(0,0)\), and the definite integral tends to
\(2\pi f_0(0,0)\). The proof writes each expression for \(f_i\) as the same
expression for \(f_0\) plus the expression for \(f_i-f_0\). The first part
converges by the fixed-test theorem composed with \(\tau\). Both orbital
expressions are \(2\pi\) times the normalized fiber integrals.
`norm_rankOneFiberDifference_le` and `norm_rankOneFiberDefinite_le` bound
those for \(f_i-f_0\) by \(2\pi(2R+1)\eta\) and \(2\pi\eta\) for every
\(t>0\).

`tendsto_rankOneOrbitalLimit_contDiff` takes \(G(p,y)\) on
\((\mathbb R\times\mathbb C)\times Y\), with \(Y\) a real normed space. It
assumes \(G\) is continuously differentiable with compact support. It proves
both limits for the tests \(p\mapsto G(p,y)\), jointly as \(t\to0^+\) and
\(y\to y_0\). The limit values are \(\mp2\pi\,G((0,0),y_0)\). The axial
radius bounds the projection of the support of \(G\). The test at \(y_0\) is
Lipschitz because it is \(C^1\) with compact support. \(G\) and its
derivative are uniformly continuous because both have compact support. So
the supremum of \(G(\cdot,y)-G(\cdot,y_0)\) tends to zero. The derivative of
this difference in \(p\) is the difference of derivatives of \(G\) restricted
to the first factor. By the mean value inequality, its Lipschitz constant also
tends to zero.

`HarrisShelstadRankOneFamilyLimitStatement` states this joint limit for a
space \(Y\) in an arbitrary universe, and `harrisShelstadRankOneFamilyLimit`
proves it from `tendsto_rankOneOrbitalLimit_contDiff`.
