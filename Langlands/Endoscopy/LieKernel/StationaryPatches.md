# The shape of a critical region

The local change of variables in the stationary phase argument requires a compact open additive subgroup on which to evaluate a Gaussian integral. This module gives the analytic facts used to obtain it.

An injective continuous linear map $D$ on a finite dimensional domain over a complete field admits a bound $\|w\|\le K\|Dw\|$. For a map $g$ vanishing at zero with derivative $D$, the error near zero is at most $\|w\|/(2K)$. Thus $\|g(w)\|=\|Dw\|$ by the ultrametric inequality, including at zero. The preimage `band` of the closed radius $r>0$ ball under $D$ is an open additive subgroup, compact when the domain is proper. It contains the radius $r/\max(1,\|D\|)$ ball and lies inside the radius $Kr$ ball.

`choose_radius` takes $r=\sqrt{C/b}$ for fixed $C>0$ and sufficiently large $b$. With $b=\|a\|$ and $w$ in the subgroup, the scaled cubic error is bounded by $CMK^3r$ for error constant $M$. This tends to zero with $r$, so `cubic_trivial` shows that the character with open kernel ignores the error.

`chart_integral` restricts a local pushforward identity to a compact subset of the chart domain. Continuity gives measurability of its compact image. Injectivity within the chart identifies the preimage of that image intersected with the domain with the original subset. The change of variables formula and the scaling rule for integrals give the claimed factor.
