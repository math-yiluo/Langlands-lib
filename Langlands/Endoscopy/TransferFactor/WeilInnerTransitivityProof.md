# Transitivity of the relative factor of an inner form

`Weil.innerFormRelativeFactorTransitivityCharZero` proves
`Weil.InnerFormRelativeFactorTransitivityCharZeroStatement` from
[WeilInnerFormCharZero](WeilInnerFormCharZero.md). This is the identity
$r_{12}r_{23}=r_{13}$ of R. P. Langlands and D. Shelstad, *On the
definition of transfer factors* (1987), §4.1, Lemma 4.1.A, p. 29
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

Fix the Weil transfer data over a nonarchimedean local field of
characteristic zero. The three points of the inner form are strongly
regular. The three values use the same twist $\psi$ and cochain $u$.
The theorem assumes that the values are witnessed and makes no existence
claim. The proof uses the conjugation equations at the points directly,
so the separate `IsBaseChangePointIso` hypothesis is unused.

Write $Q$ for the quasi-split part $\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$
and $v_{ij}$ for the relative pairing of §3.4, p. 26. Label the six
choices in the three witnesses so that the formula of §3.7, p. 28 reads
$$
r_{12}=\frac{Q(c_1)}{Q(c_2)}v_{12},\qquad
r_{23}=\frac{Q(b_2)}{Q(c_3)}v_{23},\qquad
r_{13}=\frac{Q(b_1)}{Q(b_3)}v_{13}.
$$
At each index `one_side` from [WeilInnerQuotient](WeilInnerQuotient.md)
gives isomorphisms $f_i$ of the preimage tori and
ordinary cocycles $A_i$ with values $w_i$ satisfying $Q(b_i)=Q(c_i)w_i$.
The comparison also puts the centralizer of the second image in its
torus. Thus `isStronglyRegularPoint_imageInG` and
[deltaQuasiSplitPart_ne_zero](QuasiSplitPartNonzero.md) give $Q(c_2)\ne0$.

If $x_i$ and $y_i$ are the cochains in coordinates $c_i$ and $b_i$, then
$y_i=f_i(x_i) A_i$ by the conjugator equations. Since the first coordinate
of the relative cocycle is inverted, converting it to $x_i$ multiplies
the value by $w_i$. Converting the second multiplies it by $w_i^{-1}$.
The lemmas `adjust_left` and `adjust_right` use the restrictions of $s_U$
to the two preimage tori, functoriality of the Tate–Nakayama pairing and
multiplicativity on cohomology. The uncorrected individual cochains need
no separate local constancy assumption.

The corrected pairings use only the three cochains $x_i$.
The proof pulls the three dual elements back to a common torus in
[WeilInnerCommon](WeilInnerCommon.md). The cocharacter calculation
`Triangle.dual` in [WeilInnerTriangle](WeilInnerTriangle.md) verifies
the hypothesis of `pair_mul`, giving
$$
v_{12}(v_{23}w_2)=v_{13}w_1w_3^{-1}.
$$
Substituting the three expressions for $Q(b_i)$ and cancelling $Q(c_2)$
gives the identity for the relative factor of §3.7.
