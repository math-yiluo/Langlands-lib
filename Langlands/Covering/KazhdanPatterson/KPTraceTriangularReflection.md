# Coordinate reflections in a triangular average

Let $r_i$ be the diagonal reflection in coordinate $i$. Its conjugation
on the upper unitriangular group is `reflectionUpperEquiv i`. It preserves
upper triangularity and the diagonal entries. Its square is the identity, so
the positive Haar scaling factor of this automorphism has square one and is
one. This proves `reflectionUpperEquiv_map` for any left Haar measure.

Suppose $d$ lies over $r_i$ under a covering projection. For the triangular
lift $b$ of `KPTraceRealTriangularLift`, `lift_reflection` gives

$$ d b(t,u) = b(t,r_i u r_i) d. $$

Indeed both sides lift the same base map, since the reflection commutes with
the positive diagonal. They agree at $(0,1)$ on the connected parameter space.

If $F(dg)=F(gd)$ for all $g$ and $da=a'd$, this identity gives
$F(a b(t,u))=F(a' b(t,r_i u r_i))$. Changing variables by the unipotent
involution proves `average_reflection`, the equality of the unipotent averages
of the two translates. This argument needs no choice of order for the lift $d$.
