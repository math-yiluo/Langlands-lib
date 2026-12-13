# Modulated sums over rational levels

This version of the argument of Weil (1965), *Sur la formule de Siegel dans la théorie des groupes classiques*, pp. 73–74, uses a separated compact level test and all real modulations. It proves a uniqueness statement for locally finite weights.

Let $e$ embed the set of levels into a real vector space. `HasFiniteLevelSupport e w` means that each compact set contains only finitely many levels of nonzero weight. `hasFiniteLevelSupport_of_compact` derives this from a closed discrete diagonal and compact support in the second factor by intersection with a compact product. For a compactly supported test $\kappa$, the family $w_i\kappa(t^2 e_i)$ therefore has finite support at every $t>0$.

`levelSum` sums these coefficients against $\exp(\mathrm i a(e_i))$ for a real functional $a$. A bound $Mt^n$ on the sum uniform in $a$ also bounds every coefficient by `norm_coeff_le_of_realModulation`. As $t$ tends to zero through positive values, the coefficient tends to $w_i\kappa(0)$ provided $\kappa$ is continuous at zero. Thus when $n>0$ and $\kappa(0)\ne 0$, `weight_eq_zero_of_levelSum` gives $w_i=0$ for every $i$.

`chartLevelSum` instead sums the integrals of the dilated test in the hyperbolic chart. With a free coordinate test of integral one, a symmetric quadratic value function and skew parameters, `smul_chartLevelSum` computes $t^n$ times this sum as `levelSum`, using the dimension and exponent conventions of `HermitianHyperbolicIntegral`. A uniform bound on `chartLevelSum` therefore suffices by `weight_eq_zero_of_chartLevelSum`. The uniform bound is a hypothesis.
