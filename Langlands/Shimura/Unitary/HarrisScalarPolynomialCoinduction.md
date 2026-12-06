# The scalar polynomial model in Harris algebraic coinduction

`harrisScalarPolynomialLie` pulls the rank-one polynomial action back
to the distinguished matrix coordinate of the Harris Lie algebra.
The evaluation point has normalized column \((e_0,1)\) and signed
covector \((e_0^{\mathsf T},-1)\). In Witt coordinates the column is the
first isotropic basis vector. The covector is twice evaluation at the
last isotropic coordinate.

The split centralizer preserves both lines. Its scalar at the
evaluation point is the last diagonal eigenvalue times the covector
parameter minus the first diagonal eigenvalue times the column
parameter. This defines `harrisScalarLeviCharacter`. The positive
split algebra kills both lines, so its operators evaluate to zero.

`harrisScalarPolynomialCoinduction` is the enveloping extension of
evaluation at this point. `harrisScalarPolynomial_moduleFinite`
uses the surjective projection to the distinguished matrix Lie
algebra and the finite generators of the projective polynomial
action to prove finite generation over the Harris enveloping
algebra.
