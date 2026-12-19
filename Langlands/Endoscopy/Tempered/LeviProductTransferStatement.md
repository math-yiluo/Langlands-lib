# The defining identity on a product of twisted Levi factors

`Langlands.Endoscopy.Tempered.LeviProductTransferStatement` separates the orbital and character calculations in the product test argument of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Lemma 6.3.1, pp. 106–107. Its input is the defining twisted identity on p. 30, written in product coordinates with explicit measures and weighted occurrences. The finite product formulation is motivated by the general tempered Levi in §D.2, pp. 181–182.

## Orbital calculation

Let $H_i$ be the factors of the Levi with continuous twists $\theta_i$, and $Y_i$ the factors of the endoscopic group with trivial twists. For each $i$ and each common parameter $\gamma_i$ there are two finite lists of rational representatives. The weighted sum on the $H_i$ side is

$$
S_i(\gamma_i,f_i)=\sum_r d_i(\gamma_i,r)\int_{H_{i,\delta_r,\theta_i}\backslash H_i}
   f_i(x^{-1}\delta_r\theta_i(x))\,d\dot x.
$$

There is a corresponding sum $T_i$ on $Y_i$. The weights on the source include the transfer factors and those on the target specify the stable orbital sum. `LeviOrbitMeasure` uses the Borel structure of the actual twisted centralizer quotient, a right invariant centralizer measure and a compatible quotient measure. `LeviOrbitFamily` requires integrability on individual orbits. For a tuple of representatives the pushforward of the centralizer measure into the product group is the product of the corresponding pushforwards.

The product sums $S,T$ integrate on the respective product **groups** modulo their twisted centralizers. They run over tuples of representatives with weights given by products of the individual weights. Thus the parametrization of classes and the multiplication of transfer factors are part of the model. Equality $S_i(\gamma_i,f_i)=T_i(\gamma_i,h_i)$ at every factor and parameter implies $S(\gamma,\otimes_i f_i)=T(\gamma,\otimes_i h_i)$ for every tuple $\gamma$. This uses the product formula for twisted orbital integrals and expansion of a product of finite sums. The model allows an empty list over a parameter with no matching rational class.

## Character calculation

For each matched factor value $z_i$ at $f_i$ assume there exists a test $h_i$ satisfying the orbital equalities and giving that value in the sum of the characters of the admissible representations $\rho_{i,b}$ with weights $p_{i,b}$. A test $h_i$ can itself be a sum of tensors if $Y_i$ is a product. The product distribution on the endoscopic side uses the external tensors $\boxtimes_i\rho_{i,b_i}$, one for each tuple of occurrences, with weights $\prod_i p_{i,b_i}$. This convention permits the component indices to be included in the individual weights.

Let $\alpha$ carry the Levi measure to product measure and the lift action to the given twists. Assume the weighted sum of twisted traces for the paired maps $A_a$ on the Levi, evaluated at $\alpha^* f$, equals the product-group endoscopic distribution at $h$ whenever $S(\gamma,f)=T(\gamma,h)$ for all $\gamma$. The conclusion on product tests is

$$
\sum_a c_a\operatorname{tr}\left(\pi_a(\alpha^*(\otimes_i f_i)) A_a\right)=\prod_i z_i.
$$

This is the sum identity of `LeviNormalizationStatement`. The product formula for characters of external tensors applies on the endoscopic side. No choice of an individual $A_a$ is inferred in this step. To use the calculation for specific endoscopic data one must identify their groups, classes, transfer factors, measures and packet weights with the specified products and realize the factor matches by tests.
