# Graph decay of Hermitian phase integrals

`framePhaseIntegral` integrates a test against the inverse Hermitian phase at each symmetric unit, with the Haar measure normalized by row coordinates. The estimate here is derived for the Fourier series of the Hermitian level density.

Use a common additive subgroup $U$ at the finite places. `frameDisplacements` imposes membership in $U$ on each of the three coordinates. The polar displacement on real triples is `realFrameRightLinear`, right multiplication by the frequency. If a nonzero rational triple and its displacement satisfy the finite constraints and have real norms at most $H$, one nonzero coordinate gives a short graph vector at radius $H$. This uses the maximum norm on triples and compatibility of right multiplication with extension of scalars.

Suppose the involution is of the second kind. Write $n$ for the dimension of its real skew space, so real triples have dimension $6n$. Under Fourier inversion and a common overlap bound $C$ of order $6n+1$ for the test and its transform, `hasGraphDecay_framePhaseIntegral` applies the squared norm estimate in `PhaseOverlapDecay`. In the absence of a short graph vector at $H=δr^3$, it gives

$$ |I(t)|^2 ≤ 2C(4/δ)^{6n}r^{-18n}. $$

Thus `frameDecayConstant` takes the larger of the $L^1$ norm and the square root of the coefficient on the right. When $U$ is compact and the algebra is a division algebra, `summable_framePhaseIntegral` obtains a positive separation scale and applies `summable_of_graph_decay` to deduce absolute summability under these hypotheses.
