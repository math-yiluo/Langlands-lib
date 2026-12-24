# Proper Levi reduction for an induced stable input

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.7.4 p. 402, treat first the case $A_{M'_\epsilon}\ne A_{M'}$. The stable
input is induced from a proper Levi $R'$, and transfer commutes with this
induction. `InducedComparisonStatement` gives the reduction of the tensor
identity of II.3.8 p. 294 once the inducing distribution and the two diagrams
are specified.

For a stable distribution $\tau$ inducing $\delta$, write $\gamma$ for its
transfer. The parallel induction formulas II.3.10 and II.3.12 pp. 296–300
use the same determinant $d_R^G(M,L)$ and the same restriction on logarithmic
germs, in common denominator coordinates. The convention for the subscript of
$d$ is explained in `EndoscopicInduction`. For either coefficient the formula
in the full germ tensor space is

$$\sum_L d_R^G(M,L)\sum_{J'\mapsto J}
 (\mathrm{res}_L\otimes\mathrm{ind}_R^M)\rho_{J'}^L.$$

Here the lower endoscopic coefficient takes $\tau$ and the lower ordinary
coefficient takes $\gamma$. The distribution factors are quotients by the
induction annihilators. In `InducedCase` the two test restrictions from $M$
to $R$ agree in fixed Haar coordinates. `ordinaryRow` uses the orbital basis
and weights of `OrbitalWeights` in the ordinary part of `OrbitRows`. Its empty
summation index leaves that part unchanged. No stability assertion follows
from this use of the ordinary part.

Under $\mathcal A_M\subsetneq\mathcal A_R$, every contributing $L$ has
$\mathcal A_L\ne\mathcal A_G$. Thus `ProperComparison` asks only for the
individual lower identities. Together with the stable induction formulas
before transfer, they imply the equality for every upper $J$. This linear
calculation does not construct $R'$ from a diagram or prove those lower
identities for triplets.
