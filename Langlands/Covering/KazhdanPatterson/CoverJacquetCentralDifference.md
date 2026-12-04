# Detecting the central difference on the equal-block Jacquet module

The ambient group is a locally split central cocycle cover by \(\mu_n(F)\) of
\(\mathrm{GL}_{2r}(F)\) over a nonarchimedean local field \(F\), where \(r>0\)
and \(n\) is nonzero in \(F\). Use the standard parabolic of the two equal blocks.

Take an admissible Levi datum on which a lift of the block scalar
`diag(ϖⁿ I,I)` acts by the nonzero scalar `c`. At the identity, choose a
compact section with lower-chart values equal to a fixed vector times the
characteristic function of a principal matrix ball of depth `d n`.
Translate by the block scalar, divide by the half modulus, and subtract
`c` times the original section. In the lower chart, after division by `c`,
this difference is the vector times the difference of the ball indicators
at `ϖⁿ Y` and `Y`. It takes only the prescribed vector or zero as its value.
At `Y = ϖ^((d−1)n) I` the value is the prescribed vector.

Fix, for each invertible `x`, an element `j(x)` of the covered Levi lying
over `diag(x,I)`. The signed Weyl factorization at invertible `X` evaluates
this difference on `w U(X)` through the Levi element `w j(X) w⁻¹ j(X)⁻¹` and
the lower coordinate `X⁻¹`. At singular `X` the evaluation vanishes, since the support lies in
the parabolic times the opposite radical. The half modulus in the
covariance is positive. Thus the assumed nonnegative Levi coefficient
becomes a nonnegative real part at every translated upper coordinate. Its
assumed positivity on scalar powers gives strict positivity at the
coordinate inverse to `ϖ^((d−1)n) I`.

Evaluation at that point followed by the coefficient functional detects a
nonzero class of the difference in the upper coinvariants, using finite
compact averaging. The normalization of the Levi action on this quotient
makes the class equal, up to the factor `c`, to the central difference of
the original test section. This is a finite-shell use of the block cell
identity of Kaplan–Lapid–Zou (2023), §6.3, Lemma 6.8(2), equation (6.9),
p. 1077, applied to big-cell vectors as in their (6.11).
