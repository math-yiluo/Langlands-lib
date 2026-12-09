# The trace Casimir on functions of characteristic coefficients

`operatorOnCoefficients` represents the ambient trace Casimir on the
restriction to the product unitary group of a smooth function of the lower
characteristic coefficients. The representation follows from the real
second-order chain rule applied in power-sum coordinates.

The proof uses the smooth Newton map \(Q\) from `TraceCoordinates` to
express the function on matrices as the composition of \(\phi\circ Q\)
with the first \(n\) matrix power traces in each factor. It takes the real
and imaginary parts as real coordinates. For complex derivatives \(u,v\),
the four products of their real and imaginary parts are real linear
combinations of \(uv\) and \(u\overline v\). Applying these combinations to
the two complex contractions from `TraceSymbol` gives the real symbol. The
real drift is the corresponding component of `tracePowerDrift`.

The chain rule for a derivative applied to a vector gives a first-derivative
term paired with the drift and a second-derivative term paired with the
symbol. Expanding the Hessian on the real coordinate basis gives the finite
double sum in `operatorOnCoefficients`. Every coefficient and both
derivatives in this formula are smooth for smooth \(\phi\).
The identity \(Q(P(c))=c\) carries vanishing near \(c\) to vanishing near
its power-sum coordinates. The two derivatives then vanish there as well,
so `tsupport_operatorOnCoefficients_subset` bounds the topological support.
