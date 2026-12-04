# Congruence comparisons along polynomial curves

The representative calculation in `IntegralModel.congruenceLieHom_of_curve`
uses the congruence comparison of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition A.5.19. Let \(w\) be a polynomial curve in the
model and let its value at \(\varepsilon\) over the dual numbers be a tangent
vector \(Y\) at the identity. If \(b\in\mathfrak m^n\) and \(n\le m\le 2n\),
evaluation at \(b\) over the congruence ring of level \(m\) factors through
the evaluation at \(\varepsilon\). The intervening map sends
\(\varepsilon\) to \(b\bmod\mathfrak m^m\). The square of this class is zero
because \(b^2\in\mathfrak m^{2n}\). Thus the comparison of the point \(w(b)\)
is represented by \(b\) times the generic image of \(Y\).

`IntegralModel.genericCurve` extends the coefficients of the polynomial
curve and applies the generic identification of the model.
`genericCurve_eval` and `lieMap_toMul_val_of_curve` identify its
evaluations at integral scalars and at \(\varepsilon\).
`smul_lieMap_toMul_val_of_curve` evaluates at \(b\varepsilon\) to compute
the scaled tangent. These identities follow from the naturality of the
affine base-change equivalence and the fact that a polynomial algebra
map is determined by the image of its variable.

`AffinePointDescent.polynomial_ext` uses the coordinate algebra of an
affine group scheme over a field. Equality of evaluations on an infinite
set gives equality of the image polynomial for each coordinate function.
