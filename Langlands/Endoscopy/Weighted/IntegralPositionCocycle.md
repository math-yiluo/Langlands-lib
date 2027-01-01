# Integral cocycles and position defects

For the comparison of integral supports in Halleck-Dubé, Lemma 16.20,
pp. 158–159, one can work with actual cocycles on unramified points. Let
$L$ be the maximal unramified extension of the local field $F$ inside a
separable closure. `IsPositionCocycle` asks for a cocycle on
$\operatorname{Gal}(L/F)$ with values in $G(L)$ which is trivial on the
subgroup fixing some finite Galois extension $E/F$ in $L$.

* `map` transports this property along a group scheme homomorphism, and
  `of_map` reflects it if the map on $L$-points is injective.
* `defect` checks it for $\sigma\mapsto d\sigma(d)^{-1}$ in an affine
  group locally of finite type by taking a finite field of definition of
  $d$.
* `IntegralTransport.lift_defect` lifts the position defect from the
  ambient group to a cocycle in the unramified points of the represented
  centralizer. Its values lie in the subgroup cut out by the integral
  model. The stabilizer description gives the lifts, and monicity gives
  injectivity for `of_map`.

In the opposite direction, `IsPositionCocycle.integral_boundary` writes
any such cocycle with integral values in a reductive model as the defect
of an integral point. The proof uses `GaloisCocycleTowerRecovery.value`
to recover a cocycle on $E$. Its values have integral coordinates because
their images over $L$ do. The finite extension theorem
`localUnramifiedIntegralCocycleVanishing` applies by smoothness and
connectedness of the special fibre. Extending the resulting integral point
back to $L$ recovers all the specified defects. This last step applies to
the ambient reductive model and requires no smooth torus model.
