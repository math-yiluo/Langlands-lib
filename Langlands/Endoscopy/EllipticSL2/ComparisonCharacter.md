# Dual character comparison for the elliptic torus of SL₂

Kaletha, *Covers of reductive groups and functoriality*, §4.7,
pp. 69–70, passes from functions on a cover to functions on an auxiliary
extension by multiplication by a comparison character. Representations
use its inverse. Here we prove that comparison for continuous
one-dimensional representations of the elliptic torus in *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Example 3.37. The argument
also works for complex twists without a unitarity assumption.

Let \(F\) be a proper nontrivially normed field of characteristic zero,
\(E=F[\sqrt d]\) quadratic, \(T=E^1\), and \(H(y)=y/\bar y\). Assume
`LocalClasses d`. Let \(s:T\to\widetilde T\) be `rootSection` and let
\(\epsilon\) denote `liftSign`. Fix a continuous character \(\rho\) of
\(E^\times\) and put \(\lambda_1=(\rho|_{F^\times})^{-1}\).

* `genuineCharacterEquiv` identifies continuous characters \(\theta\)
  of \(T\) with `Cover.GenuineCharacter` for `EndoscopicSL2.coverExtension`.
  It sends \(\theta\) to \(p\mapsto\theta(\operatorname{pr}(p))\epsilon(p)\).
  The sign agrees with the prescribed inclusion of \(\mu_2\) on the
  kernel. Conversely every genuine character obeys the sign rule of
  `genuineSpace`, so restriction to \(s\) is inverse.
* `auxiliaryDual` sends \(\theta\) to \(\eta(y)=\theta(H(y))/\rho(y)\),
  an element of `Cover.CharacterOver` for scalars and \(\lambda_1\).
  It is injective by surjectivity of \(H\). For surjectivity, \(\eta\rho\)
  is trivial on scalars, hence factors through the quotient by \(\ker H\).
  Transport by `hilbertQuotient` gives the desired character on \(T\),
  continuous because \(H\) is a quotient map.

Composing these equivalences gives `characterComparison`. For
\(H(y)=\operatorname{pr}(p)\), the image \(\eta\) of \(\xi\) satisfies
\[
   \eta(y)\,\mu(y,p)=\xi(p),\qquad
   \mu(y,p)=\epsilon(p)\rho(y).
\]
This equation determines \(\eta\) by taking \(p=s(H(y))\).
Multiplying by the test function comparison in `Auxiliary` gives
`comparison_product`. For \(A\) corresponding to \(f\), one has
\(A(y)\eta(y)=f(p)\xi(p)\) on the pullback. The calculation is internal
to the torus and its two presentations.
