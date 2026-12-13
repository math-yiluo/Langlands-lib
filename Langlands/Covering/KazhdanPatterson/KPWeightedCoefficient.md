# Weighted absolute convergence of coefficients on the cover

`kpWeightedCoefficient` multiplies the absolute value of a matrix coefficient
by the reciprocal of the Weyl factor at its projection. The product is zero
at a zero of the discriminant. For a genuine square-integrable representation
of a locally split cover in positive rank over a nonarchimedean local field
of characteristic zero, `integrableOn_kpWeightedCoefficient` proves that this
function is integrable on the determinant window of width $rn$.

The proof uses `integrableOn_kpDiscriminantNorm` on the linear group. For an
integer $t$, translate by a scalar of order $\lfloor t/r\rfloor$. The preimage
of the slice of determinant order $t$ lies in the standard window. Translation
preserves the Schwartz space and the scalar leaves the discriminant unchanged,
so the weighted norm of any Schwartz function is integrable on this slice.

By `hasRapidlyDecreasingCoefficientsOn_kp` and
`exists_kpCoefficientNorm_schwartz`, the norm of the coefficient agrees on
each nonempty slice with the pullback of a Schwartz function. Indeed, the
determinant norm is constant there, and genuineness gives the same absolute
value for all lifts. The cover projection is proper and pushes Haar measure
to Haar measure. Pull back the integral estimate and take the finite union
over the orders in the window, using `kpDeterminantOrder_toAdd_eq` to identify
the two order conventions.
