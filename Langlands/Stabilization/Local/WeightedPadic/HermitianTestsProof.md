# Constructing the two Hermitian coefficients

`StandardChart.hermitianTests` proves `HermitianTestsStatement`. Write $P=MU$ and $P'=MV$ for the two parabolics. Choose an inducing vector of norm one for the invariant form $b$. Smoothness and continuity of the two Levi projections give neighborhoods on which the respective inflated actions fix this vector. Choose a compact open subgroup $Q$ contained in these neighborhoods and in $K$, with an opposite Iwahori factorization for $P$.

The factorization has two uses. First, `hasSourceLocalProduct_of_commonCentralizer` gives $V\cap P Q\subset U(Q\cap V)$. Second, it ensures that the projection of $Q\cap P$ to $M$ stays in $Q$, since the opposite unipotent factor of a point of $P$ is trivial and the unipotent factor belongs to $Q$.

To see why the same subgroup works in reverse, take $x\in U\cap P'Q$. The common support calculation `commonTestSupport` from `ActualCommonLeviTestSections` gives $x=may$ with $m\in M$, $a\in U\cap V$ and $y\in Q$. Now $y\in P$ and its projection is $m^{-1}$, so $m\in Q$. Thus $x=(mam^{-1})(my)$ belongs to $V(Q\cap U)$.

Use the chosen vector for each source test and its smooth dual under $b$ for each target test. Equivariance gives fixedness of the dual vector. On $K$ the test section associated to the dual vector is pointwise the smooth dual of the original test section. Indeed, off its support both are zero, and on the support this follows from the formula for the inflated action on compact elements. Consequently the dual pairing with the target section is the Hermitian pairing with the opposite source section in the first argument.

The two applications of `continuedPair_forwardTest_eq` in `ActualCommonLeviContinuedTests` now compute precisely the desired two Hermitian coefficients. `compactAdjunctionTestValue_ne_zero` supplies nonvanishing of each constant.
