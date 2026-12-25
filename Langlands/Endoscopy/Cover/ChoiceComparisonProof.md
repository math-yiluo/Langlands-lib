# Proof of the comparison at one quasi-split choice

`Langlands.Endoscopy.Cover.choiceComparison` proves `ChoiceComparisonStatement`.
The argument follows the cancellation in Kaletha, *Covers of reductive
groups and functoriality*, [arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2),
§4.5, pp. 65–68, within the common torus and splitting hypotheses of the
[statement](ChoiceComparison.md).

The inverse datum gives the image of $s_T$. Apply the root comparison to the
isomorphism underlying the admissible embedding to obtain a tuple and the
formula for $\Delta_{II}$. The existence field for $\Delta_{III_2}$ allows
`isDeltaIIITwoValue_deltaIIITwo` to recover the two splittings, two embedding
witnesses, their ratio $a$ and the value of the chosen pairing.

Now allow any witnesses for the matrix relation, retaining the two splittings.
The matrix comparison gives coordinates on both sides. Commuting $j(r_1)$
past $m_H$ identifies $m_Hs_X$ with $j(r_1)m_Hs_H$. Thus the section parameter
is $k=(r_G/r_H)a r_1$. Insert the tuple formula in the classical product
and put $\Delta_{III_1}$ beside $\Delta_I$ to get $d v_\chi v_3$.

At the common lift, `evaluate_choice` multiplies the given value for $r_G/r_H$
by the ordinary value for $a$ at label one. Division by the value of $r_1^{-1}$
gives the value $v_\chi v_3/\eta$ at label $t_r/t_x$ for $k$. Uniqueness in
`WeilEvaluationStatement` identifies every such value $I$ with this quotient.
This gives $d v_\chi v_3=(dI)\eta$ and its product with $\Delta_{IV}$.

Every lift $y$ over the same point as $e$ has $ye^{-1}$ in the image of the
kernel, by exactness. Injectivity recovers its kernel coordinate. The inverse
kernel character in `fibreFactor` gives anti-genuineness there, and the
zero extension satisfies the same law elsewhere. The character $\mu$ contributes
the opposite multiplier, so their product is constant on the fibre. Multiply
by $\nu$ on the auxiliary component and use multiplicativity to obtain both
kernel restrictions and the transformation under the auxiliary centre.

Finally, `deltaZero` unfolds by definition to $\Delta\cdot\Delta_{IV}$. When
the selected $\Delta_{III_2}$ equals the pairing $v_3$, substituting it in
$\Delta$ gives $\Delta=\Delta_a$, so the evaluation already obtained for
$\Delta_a$ is the one for $\Delta$ and `deltaZero`.
