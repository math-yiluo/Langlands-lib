# Integral support in centralizer cohomology

This is a conditional support calculation for the local comparison in
Halleck-Dubé, Lemma 16.20, pp. 158–159. Let $L$ be the maximal unramified
extension inside $\Omega=F^{\mathrm{sep}}$. Given a commutative group $T$
and a subgroup $J\subset T(L)$, `IntegralPositionClass` singles out those
classes in $H^1(F,T)$ represented by a cocycle obtained from a $J$-valued
`IsPositionCocycle` by restricting automorphisms to $L$ and extending the
coefficient points to $\Omega$.

For a normalized local family, let $T$ be an affine commutative group
representing the centralizer of the distinguished point $y$, and take $J$
to be `torusUnits` for this embedding and the Levi integral model. Under
`UnramifiedIntegralOrbit` for $y$, `LocalLieFamily.image_baseSupport` proves
that the image of the integral support under `classInvariant` is exactly
the set defined by `IntegralPositionClass`.

* From a supported class, take a transporter $d$ from its rational endpoint
  to $y$ with integral defect. Lift the defect to $J$ by
  `IntegralTransport.lift_defect`. The geometric transporter is the image of
  $d^{-1}$, so the positive centralizer cocycle evaluates on $\sigma$ as
  the lift of $d\sigma(d)^{-1}$. Comparison of the geometric endpoints
  identifies the original rational class.
* Conversely push the given cocycle to the integral Levi subgroup. By
  `IsPositionCocycle.integral_boundary` it is the defect of an integral
  $d$. Its geometric inverse has Galois-fixed endpoint since the defect
  centralizes $y$. That endpoint is integral after extension to $L$, hence
  over $F$. It gives a supported rational class, and the same formula for
  its centralizer cocycle gives the specified cohomology class.

Thus the image is described using just the centralizer and its integral
subgroup. The calculation allows more than one supported rational class.
