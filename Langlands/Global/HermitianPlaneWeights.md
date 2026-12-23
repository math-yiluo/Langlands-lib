# Equality of finite plane orbit weights

Use an extended diagonal Hermitian space over the finite adeles. Write
$\tau$ for the extended involution and $L$ for trace coordinates relative
to a rational basis of symmetric elements. `planeTraceTransport` is the
homeomorphism on level coordinates given, for symmetric $x$, by

$$L(x)\longmapsto L(\tau(t)xt + a + \tau(a)).$$

The linear part is `FrameAxis.first.traceTwist` at $t^{-1}$. For a unit
of level $n$ both $t$ and its inverse belong to the stable compact open
order $O$. Thus `FrameAxis.measurePreserving_traceTwist` applies with both
coefficients one, additive lattice $O$, and projector one, so the twist
and the ensuing translation preserve any additive Haar measure.

`planeTransportChart` combines this identity with the vector transport
of `HermitianPlaneTransport`. On the compact open pivot region it
intertwines the finite plane level map with `planeTraceTransport`. Both
scale factors in `IsFiberChart` are one.

`IsNormalizedPlaneFamily.orbit_mass_eq` compares two rational levels
with integral plane parameters $b,d$. It assumes a level unit $t$ such
that $\tau(t)bt-d$ is supported on a summand with the pivot property,
and measurability of the second orbit. Take the continuous reciprocal
from `HasPlanePivot.exists_reciprocal` and shift by the involution of
this difference. The first orbit is the exact preimage of the second,
so evaluating at the first level vector identifies the image level.
Apply `IsFiberChart.map_eq` to the transport and the identity chart
using the same continuous finite disintegration. Evaluation on the second
orbit gives the asserted equality of masses, since both orbits lie in the
pivot region. The comparison holds at the specified levels by continuity
of the densities.
