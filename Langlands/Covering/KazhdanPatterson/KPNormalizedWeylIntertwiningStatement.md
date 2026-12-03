# The rational Weyl identity for normalized genuine intertwiners

`KPNormalizedWeylIntertwiningStatement` gives Kazhdan–Patterson Theorem
I.2.6 as an identity after multiplication by the normalizing
denominators. Let \(F\) be nonarchimedean local with a primitive \(n\)-th
root of unity, \(n\geq1\) and positive rank. Use the parameter-\(c\) cocycle
from the central Steinberg kernel and its homomorphism to \(\mu_n(F)\)
with root defects \(H(x,y)^{-1}\), with \(H\) the arithmetic Hilbert symbol
or its inverse. Use its diagonal formula, local splitting and a genuine
continuous inducing datum.

## The normalization

Take an additive Haar measure on \(F\) with mass \(m\) on \(\mathcal O_F\).
For the three Weyl elements \(w_2,w_1,w_1w_2\), use the product lift for
\(w_1w_2\) and the measures on the respective inversion subgroups giving
mass \(m^{\ell(w)}\) to their integral parts. Write \(J_w\) for the
pole-cleared standard operator, evaluated at the identity of the
unramified parameter torus. Its defining global family has the Laurent
and integral agreement properties of `IsKPRegularizedIntegralFamily`.
The identity twist is the original inducing datum, so this specialization
is an operator on the original smooth fibres.

Let \(\chi_\alpha=\omega_\alpha^n\). In each operator's source fibre the
conductor and measure factor and the remaining denominator are
\[
 a_w=\prod_{\alpha>0,\,w\alpha<0}
       |n|_F^{-1/2}q^{f(\chi_\alpha)/2}m^{-1},
 \qquad
 d_w=\prod_{\alpha>0,\,w\alpha<0} E(|\cdot|_F\chi_\alpha),
 \qquad E=L^{-1}.
\]
The quotient \((a_w/d_w)J_w\) is the normalized operator on the locus
where \(d_w\ne0\). For \(w_1\), the source fibre is the \(w_2\) pullback.
The Lean equality reads
\[
 d_{w_1}d_{w_2}a_{w_1w_2}J_{w_1w_2}
 =d_{w_1w_2}a_{w_1}a_{w_2}(J_{w_1}\circ J_{w_2}).
\]
The actual two-stage Weyl pullback is identified with the pullback for
the product by `KPPrincipalSeriesCharacter.weylTwist_mul`.

Division by the three denominators recovers the printed composition
formula at every common regular parameter. At a root character equal
to \(|\cdot|_F^{-1}\), the shifted Euler factor can have a pole. The
identity after multiplication remains meaningful on those fibres.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See the normalization and Theorem I.2.6 on pp. 67–70 (PDF pp.
34–37), and the regularized family and its factors on pp. 62–67 (PDF
pp. 29–34). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
