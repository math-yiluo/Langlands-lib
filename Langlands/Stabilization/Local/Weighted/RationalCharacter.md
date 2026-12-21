# Evaluating rational characters near the identity

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, end of II.1.8, pp. 208–209, and II.1.9, pp. 209–210, uses
rational linear forms on the split torus in the weighted integrals
with $B$. Let $F$ be a non-archimedean local field of characteristic
zero. Choose a basis of the character lattice, so a torus point has
coordinates $t_i\in F^\times$ as in `LogGerm.Torus` and a rational
character has coefficients $\chi_i\in\mathbb Q$.

`scalarExpChart` chooses the local chart for $x\mapsto\exp(x)-1$
from `UnitConjugation.exponentialChart`, with the complete ultrametric
structure `LocalGalois.localNormedField` inducing the given topology.
Write $H_i$ for its inverse at $t_i-1$ near the identity.
`logPairing` is $\sum_i\chi_i H_i$, and `rationalEval` is

$$
\exp\left(\sum_i\chi_i H_i\right)
=\exp\left(\frac{(n\chi)(H)}n\right).
$$

This is the formula of II.1.8 for every positive integer $n$ clearing
the denominators. Only germs at the identity are used. The total
functions away from the chart have no prescribed interpretation.

`rationalBase` uses the residue-normalized absolute value of
$\chi(t)-\chi(t)^{-1}$, so a uniformizer has absolute value the reciprocal
of the residue cardinality. For `rationalCorrection`, `χ α` gives the
coordinates of the restricted root $\alpha$ and `ρ α` its coefficient
on the split component. The input positive set consists of the **scaled**
roots positive for the parabolic. `correctionFamily` takes the product
over their distinct restrictions, at $i\Lambda/2$, as in the formula
for $r_{\tilde P}(\gamma,a,B;\lambda)$ preceding II.1.9(4).
That product is used in general position, where the bases do not vanish.
