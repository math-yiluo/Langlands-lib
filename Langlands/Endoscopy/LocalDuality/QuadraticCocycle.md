# A locally constant cocycle for the quadratic norm boundary

Let $E/F$ be quadratic in characteristic zero, fix a separable closure $K/F$
and an embedding $\tau:E\to K$, and choose $t\in F^\times$. The construction
`quadraticBoundaryCocycle` represents the image of $t$ under the connecting
map for the norm sequence. It takes values in geometric points of the
norm-one torus. `quadraticBoundaryClass_spec` proves `IsNormBoundary` for
its class `quadraticBoundaryClass`.

## Construction and proof

Take $w$ from `quadraticNormLift` in `LocalDuality.QuadraticBoundary`. The
tensor norm of $w^{-1}\sigma(w)$ is $1$ because $w$ has norm $t$ and the
action fixes $t$. By `WeilGm.norm_affineUnits` and `kernelPointsEquiv`, this
ratio gives `quadraticBoundaryPoint`. The inclusion is injective and respects
the action, so the cocycle law follows by cancellation in the Weil restriction.

`quadraticBoundaryCocycle_coordinate` gives the value $1$ at $\tau$ when
$\sigma^{-1}\tau=\tau$, and $t$ there otherwise. To show local constancy, fix
$\sigma$ and vary $\rho$ in the open neighborhood where $\sigma\rho^{-1}$
fixes $\tau(E)$. This is the open fixing subgroup argument also used in
`Weighted.RootOrbitUnits`. The two inverse translates of $\tau$ coincide
there. Since the norm and the $\tau$-coordinate determine a point by
`splitWeilPoint_ext`, the cocycle is constant on this neighborhood. Passing
to the class with `lcClass` and applying `isNormBoundary_of_splitWeilPoint`
proves the required boundary identity.
