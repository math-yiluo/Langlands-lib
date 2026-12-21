# Matching and the normalized constant term

`Langlands.Endoscopy.Transfer.ConstantTermStatement` concerns a single matching pair over a nonarchimedean local field of characteristic zero. It gives a regular descent formula, a criterion for its extension, linearity over a finite family of Levi embeddings and a vanishing assertion.

## Integral conventions

Use [the matching equation](Matching.md) and the [source and auxiliary coordinates](../SimultaneousTransfer/LocalCoordinates.md) with convergent orbital integrals. For a twisted Levi inclusion $j$, the source map `sourceConstant` sends $f$ to

$$
 f_{\widetilde P}(y)=\delta_{\widetilde P}(y)^{1/2}
 \int_{U(F)\times K}\omega(k) f(k^{-1}j(y)u k)\,du\,dk .
$$

The test formula follows Waldspurger, *La formule des traces locale tordue*, §5.4, p. 125 (`waldspurger-2012-formule-traces-locale-tordue`). The weight agrees with the source orbital integral. [ParabolicIntegral](../SimultaneousTransfer/ParabolicIntegral.md) explains the discrepancy with the formula printed in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.1, p. 56 (`moeglin-waldspurger-2016-twisted-stabilization-1`). In particular, conjugation by $uk$ there would give a constant integrand at the identity of an ordinary group.

For the auxiliary Levi inclusion $j_1$, projection $\pi$ and unique lift $u_1$ of the unipotent element, `targetConstant` takes $g$ to

$$
 g_{\widetilde Q_1}(z)=\delta_{\widetilde Q}(\pi z)^{1/2}
 \int_{U_Q(F)\times K_H}g(k^{-1}j_1(z)u_1 k)\,du\,dk .
$$

Here the compact and unipotent measures are downstairs. Conjugation uses any lift of $k$. The inverse central character is preserved. Both restrictions use the Iwasawa measures and matching centralizer measures of [source restriction](../SimultaneousTransfer/SourceRestriction.md) and [auxiliary restriction](../SimultaneousTransfer/AuxiliaryLevi.md). For ordinary data the twists and $\omega$ are trivial.

## Descent and extension

The statement isolates the matching calculation in Mœglin–Waldspurger I.2.4, pp. 34–35, I.3.1, pp. 56–57, I.3.3, p. 60, I.3.4, pp. 62–63 and I.4.11, pp. 95–96. A `RelevantLevi` supplies both restrictions, matching data at the lower level and [compatibility](../SimultaneousTransfer/LeviMatching.md). This includes equality of the twist determinants, geometric norm compatibility on common rows, comparison of the bifactor ratios and agreement at a reference pair when the common domain is nonempty.

For $f,g$ matching upstairs and a common row $p$, the normalized stable orbital integral of $g_{\widetilde Q_1}$ equals `RelevantLevi.row`, namely

$$
 b_M \sum_{x\in R_p} \Delta_{1,M}(p,x)
 [I_x(F):I_x^\circ(F)]^{-1} D_M(x) O_x^\circ(f_{\widetilde P}).
$$

Here $b_M$ is the lower twist root, $D_M$ is the square root of the absolute moving determinant and $R_p$ represents rational classes in the lower matching locus. A common row is a lower row regular under the upstairs inclusion whose image is an ambient row. The assertion on these rows uses no existence hypothesis.

Suppose common rows are dense among all strongly regular auxiliary Levi points and normalized stable orbital integrals of Levi tests are locally constant there. Then existence of *some* match for $f_{\widetilde P}$ is equivalent to $g_{\widetilde Q_1}$ being such a match. This uses equality of the stable orbital integrals of the two tests on the dense set. The density and local constancy assumptions are explicit, as in [RegularDetection](../SimultaneousTransfer/RegularDetection.md).

For a supplied finite family of such occurrences in the same target Levi coordinates, with weights $w_i$, the stable orbital integral of $\sum_i w_i g_{\widetilde Q_{1,i}}$ is the sum of the corresponding weighted rows, wherever all lower rows are defined. This requires the extension hypotheses for each occurrence. Enumeration of embeddings and any multiplicities are inputs. Finally, if every applicable ambient matching locus above a target Levi is empty, the stable orbital integrals of its constant term vanish on these ambient rows. With density and local constancy its class in the stable orbital quotient is zero.
