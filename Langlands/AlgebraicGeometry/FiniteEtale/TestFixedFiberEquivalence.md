# Lifts of connected tests to finite étale covers

`testHomFixedFiberEquiv` identifies lifts of an arbitrary connected locally
noetherian test scheme to a finite étale cover with points of the geometric
fibre fixed by the image of the test's fundamental group. The identification
is the finite étale fibre correspondence used in
`HarrisIntegralCMLevelOrbitCoverTestEquivalence`, expressed for arbitrary
finite étale covers and scheme universes.

A test lift is a section of the pullback cover by the pullback universal
property. The identity cover of the test has one point in its geometric
fibre. The geometric continuous-action equivalence gives a section from a
fixed point by lifting the equivariant map from this singleton, and its
faithfulness detects equality of sections. Equivariance of the canonical
pullback fibre bijection transports fixedness to the original cover.

The correspondence evaluates the lift by precomposing it with the given
geometric point. `pathPushforward_testFiberPoint` proves the compatibility
of this evaluation with transport along a path of fibre functors on the test.
The proof applies path naturality to the unique lift to the identity cover.
