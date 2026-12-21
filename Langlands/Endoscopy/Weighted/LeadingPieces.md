# The position integrals in leading localization

`LeadingPiecesStatement` is the simultaneous form of formula (13) in Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, pp. 1805–1806. The discriminant factor is written using the toral coordinates of *Endoscopie et changement de caractéristique* (preprint), §5, pp. 48–51.

Assume the two inherited models, prime and rank bounds, paired toral inputs, and common finite grade with invariant test $\varphi$ of `LeadingLocalizationStatement`. Fix leading centralizers with `Aligned` data, changes of ambient chart by paired Levi elements, common transport $s$ after the change and restriction $u$ to the centralizer roots. Assume metric invariance and depth-zero admissibility of the special bases in the original groups and the centralizers.

Write $H$ for the leading centralizer in one field, $j$ for its inclusion, $b$ for the residual Lie element in $H$ and $K$ for the full fixer at the test position. `Inherited.Centralized.inclusion` is the continuous homomorphism of rational points induced by $j$. At a representative $n$, with test $\psi$ on the centralizer grade, `Aligned.positionValue` is

$$
 P(n,\psi)=D_H(b)^{1/2}\int_K\int_{H_b(F)\backslash H(F)}
 v_M^G(j(h)nk)\,\operatorname{infl}(\psi)(\operatorname{Ad}(h^{-1})b)\,d\dot h\,dk.
$$

Here $dk$ is the restriction of the original group measure, normalized at the special base. The inner quotient uses the centralizer measure. `Aligned.PositionIntegrable` requires integrability of the integrand on the product, allowing the order of integration to be reversed.

The conclusion supplies a finite list of positions $w_i$ admissible for both $s$ and $u$ at the original depth $d$, common finite centralizer grades with tests $\psi_i$, and common residual models. In each field representatives $n_i$ carry the original position to $w_i$ across the change of chart. Each piece is integrable in the stated sense. The full fixers of $w_i$ in the centralizers have the same volume $m_i$ in the two fields. With original roots $R$, surviving roots $T$ and residue cardinality $q$, the value in **each field** is

$$
 \sum_i \frac{q^{-d\,\#(R\setminus T)/2}}{m_i}\,P(n_i,\psi_i).
$$

The volume in the denominator comes from the intersection of the conjugated compact with the centralizer. The leading translation of the restricted test is absorbed into $\psi_i$. The integral retains the ambient Arthur weight for the following parabolic decomposition.
