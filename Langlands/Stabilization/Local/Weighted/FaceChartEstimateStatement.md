# Power estimate from logarithmic charts on the faces

`FaceChartEstimateLaws` combines the analytic argument of Mœglin–Waldspurger, volume 1, II.1.2(3), pp. 187–189, with the comparison in II.1.5(1)–(4), pp. 194–196. For a fixed ultrametric local field and polynomial degree bound $D$ there is a common positive exponent, chosen before the group data, point, split torus coordinates, scale and test.

Use the modified rank-one coefficients `splitAt`, the measured integrals `perturbedJ` and the modified corrected sum $W_f$ of `PointPerturbation`. Assume the root character and indivisibility conditions of the comparison, the pointwise weight expansion `FaceExpansion`, compatibility on the faces and integrability of the indicated orbit densities near the identity in general position. The radius $r$ is nonnegative and tends to zero at the identity.

For every test and every face assume that the corresponding Arthur sum on the normalized constant term agrees eventually on **the original off-wall set** with an element of

$$ V=\operatorname{span}_{\mathbb C}(\texttt{chartFunctions}\ r\ D). $$

These functions are given by integrals over compact sets with products of logarithms or absolute logarithms of norms of polynomial vectors. The degree bound concerns the integration variables. The parameter maps have displacement bounded by a constant times $r$, with nonvanishing in the sense of `LogChart.Nonvanishing` at the central parameter.

Then `Converges` holds. For each $f$ there is $g\in V$ agreeing eventually with $W_f$ on that same locus, with $K_f=\texttt{modifiedValue}(f)=g(1)$. For some $c>0$ one has eventually

$$ |K_f-W_f(t)|\le c r(t)^s. $$

Cutting the test by a height multiplier $b$ multiplies $K_f$ by $b$ at the height of the embedded point. The chart expansion of each Arthur sum is an input. No prior power bound or convergence of those sums is required.
