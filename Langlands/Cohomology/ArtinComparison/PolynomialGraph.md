# Polynomial equations for lines with polynomial direction

For a tuple of polynomials \(a_i(u)\), the substitution
`PolynomialGraph.graphMap` sends \(P(u,w)\) to the polynomial \(P(u,t a(u))\)
in \(t\) with coefficients in the polynomial ring in \(u\). Its kernel
`PolynomialGraph.graphIdeal` is prime because the target is a domain.
The kernel contains each \(a_j(u)w_i-a_i(u)w_j\) and its equations vanish
along the zero section \(w=0\).

`PolynomialGraph.graphColumn` extracts the coefficient of \(t\) after
substitution along one coordinate direction. An induction on \(P\) gives
\([t]P(u,t a(u))=\sum_i a_i(u)[t]P(u,t e_i)\), where \(e_i\) is the
coordinate vector. Thus each kernel equation supplies a polynomial relation
among the \(a_i\). Over \(\mathbb C\), evaluation at a fixed base point
identifies each extracted coefficient with the derivative at zero along
the corresponding coordinate line.
