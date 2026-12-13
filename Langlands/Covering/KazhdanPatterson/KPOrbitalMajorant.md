# Transfer of elliptic orbital continuity by a varying majorant

`HasBoundedContinuousOrbitalAverage` packages the analytic hypotheses of
`BaseChange.integral_orbitalCoefficient_eq_of_tendsto`. The functions of the
conjugating variable on the central quotient are integrable with locally
bounded $L^1$ norms, and their integrals are continuous at the specified
point.

`hasBoundedContinuousOrbitalAverage_of_schwartzMajorant` proves these
properties at a lift of a regular elliptic element for a continuous function
on the cover. The hypothesis is that, for all nearby elements and all
conjugators, the absolute value at each conjugate is bounded by the real
part of a fixed continuous Harish-Chandra Schwartz function evaluated at
its projection to the linear group.

Push the central quotient Haar measure to the linear central quotient by
`kpCentralQuotientProjection`. This gives a Haar measure. The linear
orbital theorem (`ellipticSchwartzOrbitalContinuityReduction` applied to the
uniform bound from Hecke local constancy and nearby finiteness) gives the
required control for the majorant. The orbital integral of the real part
is the real part of the linear orbital integral. It is continuous at the
point in question and bounded above by the uniform orbital norm bound.

For the transfer of continuity, write $f_x$ for the orbital function and
$g_x$ for its real majorant at $x$. At the point $a$ of interest, set

$$k_x=\max\{\lvert f_x-f_a\rvert-(g_x-g_a),0\}.$$

Then $0\le k_x\le 2g_a$ near $a$, and pointwise continuity implies $k_x$
tends to zero. Dominated convergence applies to $k_x$. Integrating the
inequality $\lvert f_x-f_a\rvert\le k_x+g_x-g_a$ proves the claim by
continuity of the majorant integrals. This argument is isolated in
`continuousAt_integral_of_continuousAt_majorant`.
