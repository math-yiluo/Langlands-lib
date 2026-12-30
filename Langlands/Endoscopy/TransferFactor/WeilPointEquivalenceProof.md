# Transfer factors at corresponding endoscopic points

`Weil.pointEquivalence` proves both parts of
[`Weil.PointEquivalenceStatement`](WeilPointEquivalence.md) over a
nonarchimedean local field $F$ of characteristic zero. Let $D,E$ be
ordinary matrix data and let $\alpha:H\to J$ be an $F$-isomorphism
satisfying [`IsPointTransport`](WeilPointTransport.md) with $x$.
The [equivalence of data](../Data/Basic.md) requires the multiplier
$x s_D x^{-1}s_E^{-1}$ to lie in $Z(\widehat G)$. Conjugate **both** Weil
sections by $x$. This includes the action of a compatible automorphism
when $D=E$ and $H=J$.

This is the comparison at the end of Langlands–Shelstad, *On the definition
of transfer factors* (1987), §4.4, p. 34, with the change of group in
§1.2, pp. 5–6. The matrix convention restricts the multiplier in §1.2(iii)
to the ambient dual center. The page numbers refer to the retained PDF
`langlands-shelstad-1987-definition-transfer-factors` (SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## Quasi-split product

Start with the choice for $E$ at $(\alpha(h),g)$, where $g\in G(F)$ is
strongly regular. [`PointTransport.pull_choice`](WeilPointChoice.md)
gives a choice for $E$ at $(h,g)$ with the same $\Delta_0$, the conjugate
of $j_H$ and the same conjugated sections. The rational splitting of $H$
comes from the fixed Weil transfer data for $D$. Thus
[`deltaZeroEquivalence`](WeilDatumEquivalenceProof.md) at $(h,g)$ compares
this product with the one for the given choice for $D$. Only $D$ needs
the fixed transfer data hypothesis.

## Relative factor for an inner form

Fix a geometric inner twist $\psi:G'\to G$ and strongly regular
$g,g'\in G'(F)$. In the [relative factor](InnerForm.md) of §3.7, p. 28,
write $Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$. Pull back the
two choices witnessing the value for $E$ at $\alpha(h),\alpha(h')$.
The two products $Q_1,Q_2$ in the ratio $Q_1/Q_2$ are preserved separately.

For the single relative pairing $\Delta_{III_1}$ of §3.4, p. 26, retain
the quotient $U$, its two maps and the cochain for $E$. To identify the
predicates `IsDeltaIIIOneRelValue` for each $w\in\mathbb C^\times$, keep
the class in $H^1(F,U)$, the fixed dual element $\kappa$ and their
pairing witness. Inside `IsSUElement`, fix the two conjugating
isomorphisms on the $G$ side. For each of them,
[`PointTransport.coordinates`](WeilPointCoordinates.md) converts the
endoscopic conjugator, isomorphism and cocharacter equation in either
direction. The same lattice map $\varphi$, both equations restricting
$\kappa$ and the condition on the saturated lattice then work unchanged.

Equality of the two predicates transfers existence and, by congruence,
identifies the values chosen by `deltaIIIOneRel`. Hence the original value
for $E$ is also witnessed at $h,h'$. Now
[`innerFormRelativeFactorEquivalenceCharZero`](WeilInnerEquivalenceProof.md)
compares it with the value for $D$ at those points. The two evaluations
may use different cochains for $\psi$ and independent admissible choices.
The argument compares given evaluations and requires no construction of
matching choices from the points alone.
