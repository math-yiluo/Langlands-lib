# Controlling a correction by a strip of multipliers

Arthur, *A stable trace formula I*, §3, (3.3) and Proposition 3.1 on pp. 37–38 give a multiplier estimate for the full invariant family. *A stable trace formula III*, §4, Lemma 4.1 on pp. 44–45 concerns the discrete terms. The following sufficient criterion for passing between estimates is derived from `ExpansionStrip` and the integral formulas for `LeviForms`. It is independent of the classification argument in the proof of Lemma 4.1.

## Bounds at a single radius

`stripForms ρ r` consists of functions $D$ of the multiplier for which some $C\ge 0$ gives $|D(g)|\le CU$ whenever $g$ is a bounded test with positive support bound and $U>0$ bounds the modulus of its Laplace transform on the whole Hermitian strip of width $r$. The constant is independent of the support bound. The functions need only agree on those tests for `stripForms.congr`. The submodule operations are pointwise. No linearity in $g$ is required.

`stripForms.integral` integrates an almost everywhere majorization by $c(x)U$ with $c$ integrable, using $\int |c|$ for the cost. `integral_scalar` applies when the integrand is almost everywhere a fixed integrable density times the transform at some point of the strip. The point may depend on $g$ and $x$ because only a bound is used. The norm inequality for the Bochner integral holds even with the totalized integral convention. Applications identifying the integral as a distribution may need separate integrability.

For `leviTerm`, the inverse Fourier density `heightDensity` of the weighted sum of Schwartz height functions is integrable. `LeviFamily.atZero_eq` identifies the term with its integral against the multiplier along a family in the strip. This uses the Fourier calculation for the kind of expressions in Arthur III, §4, Lemma 4.3 on pp. 54–55. Applying `integral_scalar`, summing and using congruence give `leviForms_le`.

## Passing to a family

`PointwiseEstimate.of_difference` assumes a pointwise bound of rate $k\ge 0$ and width $q$ on $A$ and membership of $A_t-B_t$ in `stripForms ρ r` at each $t>0$. It gives the same rate for $B$ on the wider strip of width $\max(q,r)$. The cost at a given radius can be enlarged by the correction cost there, since $1\le e^{kN}$. In particular `LeviExpansion.pointwise` passes from the signed estimate for $B-D$ to a pointwise estimate for $B$ when $D$ admits a finite Levi expansion with a common width. No summability of the correction costs or tail estimate for $B$ is deduced. An application to the ordinary discrete family requires identifying and controlling its difference from the full invariant family.
