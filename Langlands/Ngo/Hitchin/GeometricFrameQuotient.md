# Geometric fibres of the quotient by change of frame

Fix a field-valued parameter, a mark and a rigidified representation
$E$ for a smooth coefficient group. Write $M$ for the group at the mark.
This module gives the geometric-fibre comparison in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.5.6 and Proposition 4.5.7
(pp. 62–63). For each algebraically closed field $K$ with a map from
$\operatorname{Spec}K$ to the parameter field's spectrum,
`geometricQuotientEquivalence` gives an equivalence
$$
  [E/M](K) \simeq \mathcal P(K).
$$
The left side is the fibre of `FppfTorsor.QuotientObject.quotient`
for `framingAction`. Its objects are scheme torsors under the pulled-back
marked group with an equivariant map to the pulled-back framed group.
The right side is the fibre of `parameterStack` of unframed torsors on
the curve. The conclusion concerns these categories at each geometric
point. It makes no assertion of compatibility of the chosen inverses
with field extensions.

On the Picard side, `geometric_essSurj` pulls an unframed torsor back to
the mark. `FppfTorsor.geometric_section` gives a section there. By the
pullback adjunction this is a frame, so the [essential image
criterion](FrameActionChart.md) applies. Full faithfulness now gives
`geometricFrameEquivalence` from the action groupoid of $K$-points to
$\mathcal P(K)$.

On the quotient side, `QuotientObject.geometricFiberEquivalence` identifies
the fibre with the action groupoid of sections over $K$. The pullback
adjunction identifies sections with points, multiplicatively on the
group. The formula `TwistBaseChange.point_smul` identifies the actions.
These bijections induce an equivalence on action groupoids by transport
of each arrow's scalar. Composing gives the asserted comparison.
