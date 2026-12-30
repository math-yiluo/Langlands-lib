# Compact and invariant defects for a real K-space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.8.3, printed p. 1116, return to IX.7.4(1) without (Hyp).
`RealDefectLinkStatement` makes this calculation on `RealKData` for
a proper Levi, with Haar measures fixed. A presentation $d$ consists of
stable distributions in the indicated subspaces for the endoscopic Levi
data. Write $\gamma$ for their sum after transfer. On an ambient compact
finite test class $f$ the three differences are

* `defect d`, the sum of the first invariant integrals minus the ordinary
  invariant integral on $\gamma$,
* `compactDefect d`, the same subtraction with compact integrals,
* `thetaDefect f`, the endoscopic compact theta value minus the ordinary
  compact theta value at the bottom Levi.

These use `RealIntegralDatum.invariant`, `RealLeviSlots.ordinary`,
`RealIntegralDatum.row` and `realComponentSum` with the same component
projections, transfers and invariant recursions as in `RealKGeometry`.
In particular the ordinary invariant rows use the normalized weighted
integral and subtract the proper Levi terms. Compact theta takes values
in the almost compact quotient.

Assume the indicated link and support results of IX.5–7, the coordinate
and fibre identities in `Links` and comparison at the smaller pairs in
`Induction`. The first conclusion, which only uses the links and smaller
comparisons, is
$$
  {}^c I^{\mathcal E}(d,f)-{}^c I(\gamma,f)
  = I^{\tilde M}(\gamma,{}^c\theta^{\mathcal E}f-{}^c\theta f)
    + I^{\mathcal E}(d,f)-I(\gamma,f).
$$
The first term uses the bottom row. With `Support` it is exactly the
component orbital evaluation on the prescribed regular sets. This is
`ComponentLink`. `Support` includes the compact bounds and the transfer
condition on distributions avoiding compact sets, as well as a finite
type condition used elsewhere in IX.7.4.

For the remaining conclusions assume `InvariantDescends`, the
well-definedness on transferred regular distributions of the invariant
endoscopic integral in the real theory of MW V.1. In these coordinates it
means equality of the sums of the first invariant integrals on any two
presentations of the same distribution. Then the compact difference
also depends only on $\gamma$. For each $f$ and component it vanishes
for every regular distribution whose support misses the twisted
saturation of a suitable compact set, on **every** presentation.
`CompactBound` expresses this support property. The construction of a
compact representative requires a further local argument.
