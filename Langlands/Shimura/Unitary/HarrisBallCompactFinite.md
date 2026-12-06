# Compact-finite vectors of the norm-one polynomial action

Let \(F\) be a nonzero finite-dimensional complex inner-product space
and \(\tau\) a regular Levi action irreducible on the stabilizer of the
ball origin. The section weight \(W\) satisfies
`W.toFun z = τ.toFun (ballLeviTrivialization z)` for every affine coordinate
\(z\).
Choose a unit complex number \(u\) whose nonnegative powers are distinct.
The central phase matrix for \(u\) lifts to the compact subgroup by
`range_ballUnitaryCompactMatrix` and acts on the coefficients by a nonzero
scalar \(\eta\) by `BallLeviAction.exists_scalar_phase`. It acts on the weighted
homogeneous vectors of degree \(n\) by \(\eta u^n\).

`continuousFinite_ballUnitaryCompactAction` applies the resulting eigenspace
decomposition to identify the compact-finite vectors of the closed
weighted polynomial space with the algebraic sum of the homogeneous
degrees. Mapping that sum into the ambient \(L^2\) space gives the
algebraic weighted polynomial domain `ballPolynomialDomain`. The equivalence
`ballUnitaryCompactFiniteEquiv` uses this identification and preserves the
underlying \(L^2\) vector.
