# Separation in the recursive discrete comparisons

This module isolates the final limiting argument in Arthur, *A stable trace formula III*, §4, Proposition 4.2, pp. 45–53 and 60–61. It uses the multiplier estimate comparing (4.3) with (4.4), its counterpart for the quasisplit subtraction, and the form of the proper Levi terms in Lemma 4.3 (p. 54).

## Analytic hypothesis

For a fixed test and a family of transformed evaluations $B(t,g)$, `Multiplier.LeviEstimate` requires that at each sufficiently large imaginary cutoff $R$ there be a finite set $S$ of nonnegative radii containing the chosen $\tau$, a constant $C$ and a finite sum $H$ of `LeviFamily.atZero` evaluations satisfying

$$
\left|\sum_{t\in S} B(t,g)-H(g)\right|\leq C e^{kN} U.
$$

Here $g$ is an invariant smooth multiplier test supported within radius $N>0$. The estimate is required for every positive upper bound $U$ for its transform on the part of the Hermitian strip of real bound $r$ where the imaginary part has norm at least $R$. The constant and both finite expansions may depend on $R$, independently of $g,N,U$. Each Levi evaluation uses a positive-dimensional space of twists, a family in the strip and a finite height expansion with Schwartz functions. The index sets and twisting spaces are taken in `Type`.

`LeviEstimate.zero` fixes one cutoff beyond the cutoff of a `Selection`. On its powers the estimate and `Selection.vanish` give limit zero, using decay for the error and the proper Levi integral limits for $H$. If the individual evaluations converge to $d(t)$ and $d$ vanishes away from $\tau$ on nonnegative radii, the same finite sum converges to $d(\tau)$. Uniqueness gives the assertion. Membership of $\tau$ in $S$ supplies its nonnegativity.

## Applications to the two comparisons

`DiscreteInduction.Diagram.Parameters.ActsOn` requires a test $u(g)$ at the given level for each multiplier, realizing its Laplace scalars after adelic extension through the proper transfers (`Lifted`) at every nonnegative radius. The parameters have representatives in distinct Weyl orbits and a radius system `Radii` compatible with support and the shifts.

`differenceSliceAt_zero` applies the estimate to the endoscopic minus ordinary evaluation. `stableSliceAt_zero` applies it to the quasisplit residual evaluation. In each case, if the desired slice were nonzero, `Supported` and the bound of the real operator norm by the parameter size would place the target in the strip. Choose a peak there. The recursive `difference_limit` or `residual_limit` gives the individual limits at the original test. At other radii `Radii.residual_zero` kills the residual. In the first comparison, the quasisplit difference vanishes identically, and in the other case the residual equation and `Radii.trace_zero` also kill the proper part. Thus the limit comparison contradicts nonvanishing.

These implications assume the estimate including its height expansions, the strip bound, and compatible action. They do not construct local multipliers or establish the estimates for the restricted test spaces of Proposition 4.2.
