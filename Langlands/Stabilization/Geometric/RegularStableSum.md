# Stable evaluation on a regular geometric fibre

For the stable products in Arthur, *A stable trace formula III. Proof of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), we compare the projected row on test functions with the sum of orbital integrals on a chosen lift. Fix a Haar family $P$, a global regular stable class $\delta$ and a point $p$ occurring in it at place $i$. Assume that the set of places contains all infinite places and that `P.RegularImages` holds, as follows from `OnLifts` for a regular normalization.

Let $x_a$ be a family of representatives of the rational classes of regular points in the geometric fibre of $p$, in the sense of `RegularOrbit.Representatives`. The family exists and is finite by `RegularProjectionFibre`. `measures_for` obtains compatible local measures $m_a$ from `RegularImages`. For any such choice `stableSum` is the unweighted sum of actual integrals
\[
  S_p(f)=\sum_a O_{x_a,m_a}(f).
\]
`projection_sum` gives the value of `projectionIntegral` on `componentsOf δ i` as $\zeta_i(s(p))S_p(f)$ on `HeckeFactor` functions, where $s$ is the central offset. Indeed `Representatives.index` gives the bijection with the ordinary projections and `ordinaryValue_eq` allows the representatives $x_a$ in each term. Their offsets all equal $s(p)$ by freeness and geometric conjugacy. Cancelling the common unit proves `stableSum_eq`, including for two different finite index sets.

`StableAgreement` tests equality of these sums for all occurring lifts, all representative systems indexed in the ground universe and all compatible measures. `stableAgreement_iff` identifies this with equality of the projection integrals. In one direction use the finite representatives indexed by the ordinary projections, and in the other cancel the common unit. For measured systems covering the strongly regular points, `stable_kernel` accordingly characterizes equality of projected classes by these sums.

`stableEvaluation` removes the common offset factor from a projected coordinate. `stableEvaluation_apply` recovers $S_p(f)$ on every test representative. These evaluations separate classes since every projected coordinate has an occurring point. If $q$ is geometrically conjugate to $zp$, then evaluation at $q$ is $\zeta_i(z)^{-1}$ times evaluation at $p$, even if the two occurrences use different global classes. This follows by completeness at one place and equality of projections sharing a point. The statements concern occurring regular lifts and a fixed normalization family. They do not assert equality with singular distributions.
