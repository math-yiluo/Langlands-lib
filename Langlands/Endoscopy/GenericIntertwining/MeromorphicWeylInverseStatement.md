# Returning Weyl lifts and two-sided inverses

`MeromorphicWeylInverseStatement` is a consequence of the product formula of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and §A.6. It specializes the p-adic formula of `LiftProduct.IsMeromorphicProduct` in `PadicProductLaws`. The deduction of a two-sided inverse from one product and admissibility is an additional argument.

## Assumptions

Take lifts $r:D\to E$, $s:E\to D$, $t:D\to D$ and `q : LiftProduct r s t`. Assume $\tilde t=1$ and the direct multiplier $c(z)=1$ for all $z$. For the shifted classical multipliers this is the case of an identity signed product at a standard level, since an identity permutation has empty inversion sets. There is no condition here that the two individual representatives multiply to one.

Assume the source same-Levi laws `SameLeviFamily.SourceAxisLaws` on the imaginary axis, and the product and regularity conclusion `q.IsMeromorphicProduct` for the three arrows. The source set contains the standard source and `r.pullback`. Every parabolic $Q$ in it satisfies $G=QK$ for the compact open subgroup $K$, and sections extend to flat families. The standard source projection is continuous and the inducing representation $\sigma_0$ is admissible. These are hypotheses of the implication. This statement does not establish a product formula independently.

## Conclusion

There is a family of equivalences $e_z:t\sigma_z\simeq\sigma_z$ acting as the identity on the inducing space. Write $A_z$ for the operator of $r$, and write $L_z$ for the operator of $s$ on $r\sigma_z$ followed by the maps induced by `q.cast` and $e_z$. The direct operator followed by the map induced by $e_z$ is the identity. Both inverse laws hold on the actual section spaces,

$$
L_z A_z = 1_{I_D(\sigma_z)},\qquad A_z L_z = 1_{I_E(r\sigma_z)}.
$$

At every imaginary $z$ the operators use the chosen continued values. On a single dense open subset of the full complex parameter space they use the pointwise normalized quotients. There is no assertion that the separate numerator and denominator compute the continued value at a singular parameter.
