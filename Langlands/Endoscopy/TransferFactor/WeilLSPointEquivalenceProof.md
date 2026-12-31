# Transfer factors at corresponding points with the full Langlands–Shelstad multiplier

`Weil.lsPointEquivalence` proves both parts of
[`LSPointEquivalenceStatement`](WeilLSPointEquivalence.md) for ordinary
matrix data over a nonarchimedean local field $F$ of characteristic zero.
Suppose $x$ conjugates the extension of $D$ onto that of $E$ and
$$
  x s_D x^{-1}=b c s_E,\qquad b\in Z(\widehat G),\qquad
  c\in Z_{\widehat G}(\mathcal E)^\circ,
$$
where $\mathcal E$ is the image of the **whole** target extension.
Use the given [compatibility on tori](WeilPointTransport.md) of the
$F$-isomorphism $\alpha:H\to J$ with $x$ and conjugate both Weil sections by
$x$. The comparison takes $h$ to $\alpha(h)$, including for a compatible
automorphism of the same endoscopic group.

This is the equivalence assertion in Langlands and Shelstad, *On the
definition of transfer factors* (1987), §4.4, p. 34, with the multiplier
of §1.2(iii), pp. 5–6. Page numbers refer to the retained PDF
`langlands-shelstad-1987-definition-transfer-factors` (SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

## Removing the connected multiplier

Put $z=x^{-1}c^{-1}x$. By [`LS.intermediate`](WeilLSDatum.md), $z$ lies in
the identity component of the centralizer of the source extension, and
replacing $s_D$ by $z s_D$ defines a datum $A$ with the same extension.
Thus [`LS.transfer_data`](WeilLSChoice.md) gives the fixed transfer data
for $A$. Conjugation by $x$ now sends $s_A$ to $b s_E$, so the comparison
from $A$ to $E$ is [`pointEquivalence`](WeilPointEquivalenceProof.md).
It remains to compare $D$ and $A$ at the original points.

For each admissible choice, [`LS.family`](WeilLSCoordinates.md) gives
Galois-fixed coordinates $t_w$ for the whole connected family of multipliers
$w$ on the source side. The family starts at one and is continuous in every
coordinate. The adjusted choice replaces $s_T$ by $t_z s_T$.

* For strongly regular $g\in G(F)$, [`LS.choice`](WeilLSChoice.md)
  preserves the quasi-split product $\Delta_0$ at $(h,g)$. Both
  $\Delta_I$ and $\Delta_{III_1}$ pair with the same component of the
  fixed dual of $T_{\rm sc}$. The other three terms keep their inputs
  or depend on the datum only through its extension.
* For a geometric inner twist $\psi:G'\to G$ and strongly regular
  $g,g'\in G'(F)$, `LS.inner` adjusts the choices for both pairs. Write
  $Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}$. The [relative
  factor](InnerForm.md) of §3.7, p. 28, uses the ratio of the two $Q$'s
  and a single relative $\Delta_{III_1}$. The two $Q$'s are separately
  preserved. For $\Delta_{III_1}$, [`LS.relative_values`](WeilLSRelative.md)
  identifies the pairing predicates on the same quotient $U$. The
  [geometric projection](WeilLSProjection.md) enforces the saturation
  condition on $s_U$, and [connectedness](WeilLSComponent.md) gives
  Galois invariance and trivial component for the correcting character.

These steps preserve the source evaluation. Applying `pointEquivalence`
then allows independent choices for $E$, including a different cochain for
$\psi$ in the relative case, and carries both $h$ and the reference $h'$
by $\alpha$. The absolute value stays fixed. The conclusions compare given
evaluations and impose no existence conclusion for the choices.
