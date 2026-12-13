# Regular cusp moments from the identity limit

`Langlands.RealReductive.cuspidalRegularMomentReduction` proves
`CuspidalRegularMomentReductionStatement`. The analytic hypothesis is
`CuspidalIdentityLimitStatement`. This separates the use of the limit in
Wallach, *Real Reductive Groups I* (1988), §7.6.1, pp. 254–255 and p. 259,
from the Fourier argument of §7.7.2, p. 260 and §8.7.3, p. 325.

If there were no compact Cartan, the vanishing clause of the hypothesis
would contradict $f(1)\ne 0$. Now assume connectedness and fix the Cartan
and both measures in `CuspidalRegularMomentStatement`. The limit supplies
a continuous periodic factor $\varphi$ and a smooth lift twisted by
$-\rho_\Delta$. The product of its coroot derivatives at zero equals
$c f(1)\ne 0$.

1. `exists_regular_shifted_fourier` gives a regular $\lambda$ with a
   continuous character $\chi$ of differential $\lambda-\rho_\Delta$
   such that $\int\varphi\chi\ne0$. The induction in `ShiftedTorusFourier`
   detects the frequency by finite differences.
2. `CuspidalWeyl.formula` proves the Harish-Chandra parameter condition
   and gives $\Theta$ satisfying the discrete series character formula.
   At regular points the full moment integrand is a fixed nonzero sign
   times the Weyl sum of $\varphi\chi$.
3. `cartanMoment_ne_of_weyl_sum` integrates this identity. The singular
   set is null, and every Weyl translate contributes the same nonzero
   integral under the specified probability Haar measure. The moment
   has no Weyl order divisor.

The implication uses neither occurrence of a discrete series nor a
classification of representations. Its analytic hypothesis includes both
the vanishing theorem and the smooth identity limit.
