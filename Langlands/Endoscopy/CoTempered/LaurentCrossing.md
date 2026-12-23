# Laurent factors of the bottom reflection

Steps 1 and 2 in the proof of AGIKMS, Theorem 6.5.1, specialize a family
of standard operators on a mixed line. The bottom operator can have a pole
at the marked point. Here is a sufficient condition on the compact
denominator for applying the pole calculation of `MixedInversions` to
that operator.

`LaurentCrossing` specifies a Levi element \(m\) and a Laurent polynomial
in the character value \(\chi_p(m)\). The assumed formula for this value
is \(q^{-(a(\lambda_i(p)-\lambda_j(p))+c)}\), with \(q>1\) and
\(a\ne 0\). The two basis labels satisfy the strict wing inequality,
which is exactly a crossing of the two bottom orders by `bottom_crossing`.

Multiplying the Laurent polynomial by a suitable power \(T^d\) gives an
ordinary polynomial \(P\). Thus the original factor is
\[
  \chi_p(m^{-1})^d P(\chi_p(m)).
\]
The first factor is entire by the hypothesis on twists and never vanishes.
A nonzero evaluation of the original Laurent polynomial implies \(P\ne 0\).
`LaurentCrossing.denominator` uses this calculation for one factor and
`product` multiplies the units and concatenates the lists of polynomials.

`IntegralDiagram.bottomDenominator` assumes that on the mixed parameter
space the continued bottom denominator is the product of these Laurent
evaluations and a regular function of the character nonzero at the mark.
The initial region provides a point where the whole product is nonzero,
so the argument applies to every factor. `matrixOfLaurent` combines this
result with initial membership for the two changes of order and nonzero
marked denominators for the long arrows and sorted reflection. It gives
the six denominator presentations used by `PacketProducts`.
