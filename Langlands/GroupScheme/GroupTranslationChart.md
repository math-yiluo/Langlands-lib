# Rational translations between models of a group

A `GroupTranslationChart` identifies a nonempty open of a group over a
field with an open of another scheme over the field. Given charts in two
integral models of a smooth connected group, `translation` starts on the
source chart, multiplies in the group, and restricts to the open where the
result lies in the target chart. This defines a dominant partial map.

For a separated target, `maximalTranslation` is the largest representative
of the rational map. `exists_lift_chart_product` computes its value on any
test scheme where the input and its product lift to the corresponding
charts. The domain and the action are also morphisms over the ground field.

These translations formalize the transport of the group action through
birational models in [Milne, *A Proof of the Barsotti–Chevalley Theorem on
Algebraic Groups*, §4](https://arxiv.org/abs/1311.6060v2).
