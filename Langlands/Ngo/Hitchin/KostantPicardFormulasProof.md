# Geometric component maps for the twisted Kostant centralizer

`Langlands.Ngo.Hitchin.kostantPicardFormulas` proves
[`KostantPicardFormulasStatement`](KostantPicardFormulas.md). The two
component maps use the same toral lift and outer frame at the mark.
The difference between their dual images is the condition on inertia.

## Evaluation and central sections

For the existence assertion, `cameralDataOfComparison` uses the comparison
and extension of the given centralizer, the twisted regular orbit and the
cameral fixed group, root and comparison theorems. Its evaluation is
normalized, satisfies the root condition and is regular.

For the remaining assertions, take **any** normalized regular evaluation.
Transport the base of the pinning to the identified root datum. The
Coxeter bound is unchanged by `coxeterBound_map`. The commutativity of
the centralizer allows us to apply the first part of `discCentreChart`
to its line chart. The line, central frame, twisted arc and geometric arc
comparisons give sections on each geometric disc whose reductions meet
every rational component and whose chart values on compatible regular
frames are the prescribed central characters. This is `HasDiscCentre`.
The line group is smooth and affine, so `pullback_formulas` applies.

## Passage to a curve

`OnCurves` collects the conclusions for every map from a smooth proper
geometrically connected curve over a field extension, with the specified
commuting square. The square need only commute. The second part of
`discCentreChart` transfers `HasDiscCentre` along this map.

The toral cover is finite, flat and surjective, and étale on the regular
open. `toralTwistTorsor` and `twistedWeylTorsor` give simple transitivity
there. `torusChartBaseChange` carries these properties to the curve and
supplies the invariant cover map. Applying its chart assertion to the
deck formula in `cameralLineChart_spec` proves the pulled back deck law.
The outer frame cover remains finite étale and surjective, and its deck
sections still split the action. At each field point, `weylOrderUnit`
gives invertibility of the Weyl group order by transport from the original
field. This argument requires no bound on the order of the outer group.

For a geometric parameter with nonempty regular locus, `regularFibreDense`
uses smoothness and geometric connectedness to obtain an integral fibre.
It is Noetherian since it is of finite type over a field. Its nonempty
regular open is therefore dense with quasi-compact inclusion, and
reducedness makes the inclusion schematically dominant. The line-frame
identity in `cameralLineChart_spec` now lets `lineTorusEvaluation` extend
the pulled back chart to an evaluation in all frames respecting the deck
action. Here flatness of the group follows from smoothness.

## The two marked projections

In `from_evaluation`, surjectivity of both covers over the regular locus
provides splitting frames. `RegularTorusChart.geometricallyConnected`
then gives geometrically connected group fibres there. For any smooth
relative identity component, `neutralTorusChart` gives the unique regular
chart compatible with the inclusion. It evaluates a section by applying
the full chart to its image.

For every compatible chart, `splitPicardEvaluation` combines the branch
and rotation results with the tame sheet and marked Picard comparisons.
Its six local sheet inputs concern the disc parameter, the orders on a
sheet, extension along a branch, central sections, neutral division and
sheet rotation. A regular mark ensures the nonemptiness used above.
At each exceptional point the stabilizer maps to the Weyl inertia group,
so its order divides the Weyl group order. This gives the invertibility
needed for the tame sheet test, even if the outer group order vanishes
in the residue field.

Write $N$ for the cocharacter lattice and $(I,W)$ for the inertia and
monodromy subgroups of the split cameral pair determined by the lifts.
The two `SinglePicardFormula` conclusions give, under the indicated
affineness condition on each specialized group, surjections from $N$
to the Picard components. Every framed modification with the
specified cocharacter values has the class assigned by the corresponding
surjection.

For an algebraically closed coefficient field $L$, pullback of characters
along the neutral projection gives all $W$-fixed dual points. For the full
projection the image is
$$
\{\kappa \in \operatorname{Hom}(N,L^\times)^W \mid
  I \leq \langle s_i \mid \kappa(\alpha_i^\vee)=1\rangle\}.
$$
The action on $N$ is `cameralRepresentation`. The index $i$ ranges over
all roots, and `cameralReflectionSubgroup` embeds the displayed reflection
group in the extended Weyl group.

These are pointwise formulas for the geometric fibres used in Ngô Bảo
Châu, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73. Ngô states the dual comparison for diagonalizable groups over
$\overline{\mathbb Q}_\ell$. The Lean result describes the images on
points and records the marked modification maps. Interpolation of those
maps into a morphism of sheaves, as in Proposition 5.5.1, p. 98, is a
separate assertion. The cited edition is `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
