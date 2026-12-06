# Real integration and the finite Hecke sum

The test in Kottwitz (1992), §4, equation (4.1), acts by integration
against the product Haar measure. In the product coordinates
\(G_1 \times G(\mathbb A_f)\), the real scale appears as a character on
the finite factor. `finiteScaleTwistedHeckeSum` weights the
representative of each left coset \(gJ\) in \(G(\mathbb A_f)/J\) by
this character and by the complex image of its finite Hecke
coefficient. Its input has finite support on these left cosets of the
open compact level \(J\).

On a \(J\)-fixed vector, `integral_compactFiniteTest_apply_fixed`
identifies the sum with the integral of the finite test. The proof
integrates the finite sum term by term. On \(gJ\), the action on the
vector equals that of \(g\), and left Haar invariance gives each
such coset volume one.

`quotientIntegratedAction_apply_fixed` computes the action on
level-fixed vectors in the \(L^2\) space of the rational left quotient.
The prescribed finite Haar factor gives product Haar scale one.
Product integration then applies the real test on \(G_1\) to the
vector obtained from the finite Hecke sum.
