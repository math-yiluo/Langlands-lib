# Transport of a marked torus coordinate

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, pp. 381–382, pass from a trivial adjoint parameter to a
central representative. Vol. 2, VII.1.1, pp. 749–750, gives the torus
presentation, the fixed point condition (1) and the equivalence of pairs.
`DescentSourceTransportStatement` spells out the consequences for
`DescentStrict.Marked` in the coordinates of `StableParameters`.

* Write the actual coordinate of a pair as \(p.\mathrm{mu}=[t,e]\).
  It is marked exactly when \(t=z\,y/\theta(y)\) for a central \(z\).
  For every such factorization, \([t,e]=[1,z\cdot e]\). The direction of
  translation follows from `Coordinates.fibres`, where multiplying the
  torus factor by \(z\) translates the origin by \(z^{-1}\). Applying the
  same fibre criterion to a presentation with torus factor one recovers
  a factorization of the given \(t\), even when the initial witness for
  marking used another origin.
* In coordinates satisfying `FullCentre`, marking is constant throughout
  a class in `Stab`. If marked, the torus coordinate itself is the same
  for all representatives and is a `FixedOrigin`. Indeed the Weyl group
  fixes each \([1,e]\), so each generating relation of the quotient
  preserves equality to this point in both directions. The pair's fixed
  point condition then gives invariance under `C.base` by cancellation of
  the Weyl action. No equality of the cocycles is asserted.
* For a model of a frame over a number field, a lift \(t\) of the
  coordinate under `conorm` presents that coordinate at the pinned
  origin, the class of \(1\) in \(Z/(1-\theta)Z\), by `Model.present_mk`.
  The first criterion therefore applies directly to that lift.

The first and third assertions have no `FullCentre` hypothesis. In the
framed case the torus and centre are taken on geometric points. Galois
invariance of a parameter does not supply rational lifts of the point or
of the two factors. The last assertion is conditional on a supplied model.
