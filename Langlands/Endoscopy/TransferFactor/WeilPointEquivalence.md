# Equivalence at corresponding endoscopic points

`Weil.PointEquivalenceStatement` combines the group isomorphism of
Langlands and Shelstad, *On the definition of transfer factors* (1987),
§1.2, pp. 5–6, with the equivalence assertion at the end of §4.4, p. 34.
It concerns ordinary matrix data and the L-group presentation of §§3.1–3.7
over a nonarchimedean local field $F$ of characteristic zero.

Let $D,E$ be the two data, $H,J$ the endoscopic groups and $G$ the
quasi-split group. Compare $h\in H(F)$ with $\alpha(h)\in J(F)$ for the
specified $F$-isomorphism $\alpha:H\to J$. In addition to
[compatibility on tori](WeilPointTransport.md), require
`D.IsEquivalence E x`. Thus $x$ conjugates the image of the first extension
onto the second and $x s_D x^{-1}s_E^{-1}\in Z(\widehat G)$.
This is the [matrix convention](../Data/Basic.md). The extra multiplier
from $Z(\xi_E)^\circ$ allowed by LS §1.2(iii) is outside this statement.

Fix the [Weil transfer data](WeilRelativeStatements.md) for $D$.
Transport **both** Weil sections by conjugation by $x$. Use the torus
maps for $J$ related to those for $H$ by `IsPointTransport`. The choices
for $E$ must satisfy the indicated choice predicates. There is no separate
hypothesis of `IsQuasiSplitTransferData` for $E$. When $D=E$ and $H=J$,
$x\in D.\mathrm{aut}$ and $\alpha$ is an automorphism. The comparison
moves the points and the identifications together. It presupposes a
compatible $\alpha$ and makes no assertion that an arbitrary action on
$H(F)$ preserves the factor with the identifications held fixed.

The two conclusions use LS §3.7, p. 28, with the same absolute value and
independent admissible choices.

* For strongly regular $g\in G(F)$, the quasi-split products
  $\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$
  agree at $(h,g)$ and $(\alpha(h),g)$.
* For a geometric inner twist from $G'$ to $G$ and strongly regular
  $g,g'\in G'(F)$, any witnessed relative values at $(h,g;h',g')$ and
  $(\alpha(h),g;\alpha(h'),g')$ agree. The ratio of
  $\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$ at the two pairs is
  multiplied by the single [relative pairing](InnerForm.md)
  $\Delta_{III_1}$. The cochains realizing the twist may differ.

The relative convention follows the explicit splitting remark just after
the display in §3.7 and its quasi-split specialization, reading the first
denominator in that display as $\Delta_I$. Both conclusions compare
existing evaluations. They do not assert existence of matching choices.
