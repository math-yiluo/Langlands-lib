# Evaluation over the regular locus

The target `CameralRegularEvaluationStatement` relates the torus of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, (1.4.2) on p. 13,
to the fixed group and the root subgroup of §2.4, especially Propositions
2.4.2 and 2.4.7 (pp. 33–37). This is the regular comparison used to
interpret the tori in Lemma 1.9.2 (p. 19).

Assume a reduced based root datum with finite root set and finite free
lattices, good characteristic, and a twisted toral diagram over any scheme
over the field. Let a group scheme over the twisted quotient represent
either the fixed families or the root families through its evaluation.
`Evaluation.Regular` requires two consequences over the inverse image of
the discriminant complement.

1. Once an outer frame and a lift are given, evaluation is bijective on
   sections over that test.
2. For every regular parameter and every realization of the corresponding
   cameral torus, the base change of the group admits a unique isomorphism
   to that torus that gives the prescribed evaluations. `MatchesTorus`
   requires equality on every further test in each frame and lift.

This formulation uses that on the regular locus there are no geometric
lifts fixed by a root reflection and the Weyl action on lifts is simply
transitive. The regular comparison is stated here. The file proves the
change of coordinates needed to express it. `Frame.ofLift` uses the inverse
of the Cartan chart. The frame and the twisted lift determine the split
lift uniquely by injectivity of the chart. Under a combined change of
frame and Weyl translation the change of frame leaves the twisted lift
unchanged, and the inverse Weyl action remains in the original chart.
This gives `ofLift_move`. Restriction follows by comparing the frame and
the underlying twisted lift after pullback.
