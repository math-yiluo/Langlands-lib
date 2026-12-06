# Square-integrability estimate for weighted constants

Let \(G\) be `HarrisUnitaryGroup (r + 1) I d`, \(K\) its compact origin
stabilizer, and \(m\) the matrix projection `ballUnitaryMatrix r d`. Let \(F\)
be a nonzero finite-dimensional complex inner-product space and \(\tau\) a
regular Levi action on \(F\) that is irreducible on the stabilizer. The weight
`W : BallSectionWeight r F` satisfies
`W.toFun z = τ.toFun (ballLeviTrivialization z)` for every affine coordinate
\(z\). Write \(\pi\) for the action on `ballPolynomialSpace W`. The seminorm
estimate uses a left and right invariant s-finite measure \(\mu\) on \(G\)
with its Borel measurable structure.

The inverse image of the closed ball of radius \(1/2\) under \(g\mapsto
m(g)\cdot 0\) is compact by `isCompact_ballUnitaryOrbitQuarter`. Its elements
are the products \(s_z k\) with \(z\) in the closed ball, \(k\in K\), and
\(s_z=\texttt{harrisBallSection}\,I\,d\,z\). The section and multiplication
give a continuous map from the product of two compact spaces onto the inverse
image.

For a vector \(\phi\) in the closure, evaluation at an interior point is
continuous in that point by `continuous_ballEvaluateAt`. Evaluation there is
origin evaluation after applying the reflection at that point. The norm
identity in `HarrisBallPointEvaluation` makes the norm of the origin
evaluation of \(\pi(g)\phi\) equal to the norm of the point value of \(\phi\)
at \(m(g^{-1})\cdot 0\). The point-value function represents \(\phi\) almost
everywhere. Applying `lintegral_ballOrbit_inv_eq` to the squared norm gives
`eLpNorm_ballEvaluateOrigin_translates`, with seminorm
\(C_{\mu,m}^{1/2}\|\phi\|\), where \(C_{\mu,m}\) is `ballOrbitConstant μ m`.

The inner product against the weighted constant \(c_v\) depends only on the
degree-zero projection of \(\pi(g)\phi\). This projection is obtained by
applying the weighted constant embedding \(L\) to its origin evaluation.
Cauchy–Schwarz and the operator norm bound for \(L\) give
`eLpNorm_ballPolynomialConstant_coeff` with bound
\(\|c_v\|\|L\|C_{\mu,m}^{1/2}\|\phi\|\). The factor independent of \(\phi\)
is `ballConstantCoefficientBound`. It is finite when \(\mu\) is finite on
compact sets, by compactness of the orbit inverse image above.
