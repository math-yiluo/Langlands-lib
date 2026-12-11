# Geometric word polynomials on a Cartesian slice

Let \(L\) and \(c_i\) be complex weights on the complexification of a real
vector space. A local function of interest is
\[
  \kappa e^{L(y)} \prod_i \bigl(1-a_i e^{c_i(y)}\bigr)^{-1},
  \qquad a_i\ne 1.
\]
The restriction of each weight to real directions defines its exponential
on the slice. The factors are smooth near zero, since there every
denominator has value \(1-a_i\).

For a complexified direction \(v\), the derivative of
\(q_i(y)=a_i e^{c_i(y)}\) is \(c_i(v)q_i\). Differentiating the inverse
identity for \(s_i=(1-q_i)^{-1}\) gives the derivative \(c_i(v)q_i s_i^2\).
These are the two assignments in `geometricWordDerivation`. The polynomial
chain rule and Leibniz's rule give the word polynomial for the full product,
with \(L(v)\) as the scalar contribution from the prefactor. Evaluation of
the germ at zero sends \(q_i\) to \(a_i\), \(s_i\) to \((1-a_i)^{-1}\), and
the prefactor to \(\kappa\).
