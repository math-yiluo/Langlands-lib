# Recovering a stabilizer density from shrinking rectangles

`HasOrbitBallRelation w η D m b s` expresses the product formula on
small balls in an ambient chart `w`. Write $A(r)=η(w(B_r))$. The scale
$s$ is positive and finite. The stabilizer masses $D(r)$ and some
projected masses $V(r)$ satisfy

$$D(r)V(r)=sA(r),\qquad A(r)<\infty$$

for sufficiently small positive radii. The real values of $V(r)$ divided
by $r^m$ tend to $b$. Real values here and below use `ENNReal.toReal`.

`HasOrbitBallChart.relation` derives this condition from
`HasUniformOrbitScale.mass`. It takes the product of each real orbit
rectangle with a fixed measurable subgroup $C$ of finite mass in a second
factor. Its projected image must be measurable. By
`IsOrbitRectangle.prod_subgroup`, the stabilizer side is cut by the
preimage of $C$, while the projected side is a product. This multiplies
$b$ by the real value of the projected subgroup mass and scales the
ambient measure by the mass of $C$. Local finiteness and positivity on
open sets give the needed ball properties via `IsOpenBallChart.measures`.

The two limit formulas follow by taking real values and dividing by
$r^{n+m}$. If $D(r)/r^n$ tends to $a$, `ambient` gives the leading
ambient coefficient $ab/s$. Conversely, for $b\ne 0$, `stabilizer`
recovers the stabilizer coefficient $as/b$ from the ambient coefficient
$a$. The denominator is eventually nonzero by convergence.
