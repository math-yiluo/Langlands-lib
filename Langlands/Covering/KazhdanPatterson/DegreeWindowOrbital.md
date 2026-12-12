# Conjugation averages and orbital integrals on a degree window

Write $C(t)$ for the centralizer of $t$ in $E$ and $Z$ for the center of $E$.
`centralOrbitProjection` sends $xZ$ to $C(t)x^{-1}$. This continuous map
relates the convention $xtx^{-1}$ in `BaseChange.centralConj` to the
convention $y^{-1}ty$ in `TraceFormula.orbitalIntegral`.

Suppose $E$ is second countable, locally compact and Hausdorff. For a continuous
integer degree homomorphism, let $m>0$ be the degree of an element of $Z$.
Let $\mu_Q$ be the pushforward to $E/Z$ of the ambient measure restricted to
the degree interval $[0,m)$, and suppose $\mu_Q$ is inversion invariant.
With a two-sided invariant centralizer measure $\eta$ and compatible quotient
measure $\nu$, `IsCompatible.map_centralOrbitProjection` gives
$$
  (\mathrm{centralOrbitProjection}_t)_*\mu_Q = \eta(C(t)\cap D)\,\nu,
  \qquad D=\{g\in E:0\le o(g)<m\}.
$$
Indeed, inserting inversion on $E/Z$ reduces the composite map to the usual
left quotient map on $E$, so `IsCompatible.map_restrict_degreeWindow` applies.

For measurable complex $f$, `IsCompatible.integral_centralConj_degreeWindow`
then identifies the integral of $f(xtx^{-1})$ over $E/Z$ with the orbital
integral times the centralizer window mass. Measurability follows by descending
the continuous orbit map before composing with $f$. The equality uses Lean's
total Bochner integral and makes no assertion of absolute convergence.
