# Regular cameral evaluation and the associated torus

`Langlands.Ngo.cameralRegularEvaluation` proves
[`CameralRegularEvaluationStatement`](CameralRegularEvaluation.md).
For a reduced based root datum with finite root set and finite free lattices,
assume `GoodCharacteristic` and fix a toral twist over a scheme over the
field. Let an evaluation on a group scheme over the twisted quotient
represent either the fixed families or the root families. Above a regular
parameter it gives a bijection in each frame and lift. The base change of
the group is uniquely isomorphic to any supplied cameral torus by an
isomorphism preserving all these evaluations.

This compares the two functors of §2.4 of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), Propositions 2.4.2
and 2.4.7 (pp. 33–37), with the contracted product in (1.4.2) on p. 13.
That is the torus used on each side of Lemma 1.9.2 (p. 19). The comparison
assumes the models and their evaluation laws. Constructing the models and
comparing different root data are separate questions.

## From a single value to a family

`toralTwistWeyl` supplies a twisted Weyl group, and `toralTwistTorsor`
gives simple transitivity on lifts over the regular open. For two frames
$p,p'$ on the same test, `Frame.localMove` constructs a locally constant
label with values in $W\rtimes D$. Its outer part takes the outer frame
of $p$ to that of $p'$. To find the Weyl part, take the unique section
carrying the twisted lift of $p$ to that of $p'$, read it in the chart of
$p$, and invert its label. The inversion comes from the right action on
frames. On any further test the label is constant with value $q$ if and
only if the restricted frames differ by `move q`. The reverse implication
uses uniqueness in both torsors and injectivity of `ConstantFinite.sectionOf`.

A geometric frame fixed by a root reflection would therefore have both
the identity and the reflection as constant labels for its difference
from itself. Evaluating at the zero prime of the field contradicts
`ToralWeyl.reflection_ne`. Thus every family satisfies the root condition
over a regular parameter. In particular, either representation hypothesis
gives bijectivity onto all families for the identity change of torsor.

Use `pointsEquiv` to write a prescribed value as a point of the split
diagonalizable group. On each test, restrict the initial frame and compare
it with the given frame. On the fibre of a label $q$, precompose the
prescribed character homomorphism with the weight action of `weylLift a q`.
`ConstantFinite.glue` glues these morphisms to give `Extension.value`.
Its formula on constant restrictions proves naturality. Multiplication of
labels gives equivariance, and the identity label returns the starting
value. This yields a family and therefore a section attaining that value.
For injectivity, two sections agreeing in the initial frame agree on each
such fibre by the evaluation laws. Their families agree on every test by
`ConstantFinite.hom_ext_of_const`. This proves `Evaluation.bijective_of_regular`.

## Comparison over the parameter scheme

For a parameter over $B$, use the supplied twisted Weyl group and
`locally_frame_lift` to form the [torsor of pairs](CameralFrames.md) over
$B$. Both groups have multiplicative evaluation isomorphisms in its frames.
For the base change these are `baseChangePointsEquiv` followed by the
bijections just proved. `Frame.ofLift_restrict` and `Frame.ofLift_move`
transport the two evaluation laws to the pairs.

`asTwist` converts each system of evaluation isomorphisms into charts
from the same split diagonalizable group. The chart is the inverse of
evaluation composed with `pointsEquiv`. Its change of frame is the
[torus action](CameralTorusDescent.md) dual to the inverse action on
characters. Thus `TwistedGroup.comparison` with `twistMap` gives a group
scheme isomorphism. In both charts a split point has exactly the same
character values, which proves `MatchesTorus` on all further tests.
Conversely, that equality of values forces preservation of each chart by
injectivity of torus evaluation. `TwistedGroup.comparison_unique` then
proves uniqueness over $B$, even when no global pair exists.
