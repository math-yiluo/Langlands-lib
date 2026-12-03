# A component given by a polynomial root in the base ring

For a commutative ring \(R\), a root \(a\in R\) of \(F\in R[t]\) gives a section of the zero scheme
over \(\operatorname{Spec} R\) by evaluation at \(a\). This section is
a closed immersion by surjectivity of evaluation.

If \(F=(t-a)G\) and \(G(a)\) is a unit, the two factors are coprime
because \(G-G(a)\) is divisible by \(t-a\). The Chinese remainder
isomorphism identifies the zero scheme with the coproduct of the
linear factor and the zero scheme of \(G\). Evaluation at the root
is the first component inclusion, so it is open as well as closed.
The evaluation section commutes with changing the coefficients of
the polynomial.

For the deformation, take a field \(k\), an element \(a\in k\) and
a polynomial \(G\in k[t]\). The family
\[
  (t-a)(1-\lambda+\lambda G(t))
\]
has the chosen linear factor in every fibre. Inverting
\(1-\lambda+\lambda G(a)\) makes that factor an open and closed
component over the parameter scheme. Evaluation at zero always
extends to this localization and gives the linear factor \(t-a\).
Evaluation at one extends when \(G(a)\ne 0\) and gives \((t-a)G(t)\).
