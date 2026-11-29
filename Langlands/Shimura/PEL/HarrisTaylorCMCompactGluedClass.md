# The amalgamated Harris CM class and its original chart restrictions

## Scope

Fix a Harris level `U` with geometric coarse rigidity, a connected
admissible CM base `S`, and a family of étale maps `g i : W i ⟶ S` of
connected admissible charts whose images cover `S`. Take classes `v i` on
the charts that form a compatible family in the connected unpointed Harris
CM presheaf, with compact Tate-normalized chart representatives. Assume
connected geometric-point Hom faithfulness. Assume a polarized abelian
scheme over `S` realizing the Čech datum `coverDatum` of the family, in the
form of a `PolarizedCoverDescent`, and a rational algebra action on it whose
restriction along every chart map is the transported chart action
`PolarizedCoverDescent.actionAtChart`. All of these are hypotheses of the
declarations below. The polarized model and the action are supplied, and the
global class is the output.

## Construction

`PolarizedCoverDescent.gluedRepresentative` at a geometric point `s` of `S`
comprises the normalized descended polarized action, its monodromy-fixed
level `PolarizedCoverDescent.gluedLevel` at `s`, and proofs of the two
original object conditions. It defines a class at the reference point `s`.
Since `S` is connected, evaluation at `s` is a bijection from the classes on
`S` in the unpointed tower to the pointed classes at `s`.
`PolarizedCoverDescent.gluedClass` is the class on `S` that this bijection
assigns to the pointed class. Connectedness is essential here. On a general
base, evaluation at one point determines a class only on the component of
that point.

## Restriction to the charts

`PolarizedCoverDescent.gluedClass_restrict` states that the pullback of the
glued class along each `g i` is the original class `v i`.

At a geometric point of a chart, the glued level evaluates to the original
chart level transported by the inverse chart comparison, by
`PolarizedCoverDescent.gluedLevel_atChart`. Pointed pullback of level data
uses the inverse of the raw-orbit base-change equivalence, so this
identifies the fixed levels themselves. This is
`PolarizedCoverDescent.gluedRepresentative_levelAtChart`. The inverse chart
comparison is an isomorphism of rational algebra actions with a positive
rational polarization multiplier. Together with the level identification it
gives equality of classes in the original polarized-isogeny relation at the
anchor point of the chart. The representative of the chart has class `v i`
at that point. Evaluation at this point is injective on the connected chart,
which proves equality of the unpointed classes.
