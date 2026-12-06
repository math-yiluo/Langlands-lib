# Evaluation at the origin of the Harris ball

Let \(F\) be a finite-dimensional complex inner-product space and \(\tau\)
a Levi action. The section weight \(W\) is assumed to satisfy
`W.toFun z = τ.toFun (ballLeviTrivialization z)` for every affine coordinate
\(z\). The properties of the ball reflection identify an inverse to the
weight on the open ball. Since the invariant ball measure is nonzero,
the map `ballWeightedConstantsEquiv` from \(F\) to the degree-zero space
is a continuous linear equivalence.

The map `ballEvaluateOrigin` first orthogonally projects the ambient
\(L^2\) space to degree zero, then uses that equivalence to recover the
coefficient. For nonzero \(F\) and \(\tau\) irreducible on the origin
stabilizer, a central phase acts on homogeneous degrees by distinct
eigenvalues of an isometry. The homogeneous degrees are thus mutually
orthogonal. On vector polynomials, origin evaluation retains exactly
the constant term. By continuity, `ballEvaluateOrigin_weightedToLp`
identifies this map with evaluation at the origin on uniform limits of
vector polynomials on the closed ball.

This construction uses the weighted inclusion into \(L^2\) from
`HarrisBallPolynomialSpace`, the reflection identity from
`HarrisBallCocycle`, and the central phase calculation from
`HarrisBallRotation`.
