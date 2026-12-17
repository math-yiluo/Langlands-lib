# Simultaneous local frames and cameral lifts

In the setting of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§1.3.3 and (1.4.2), one needs both an outer frame and a lift of the
regular parameter on the same étale test. `ToralTwist.locally_frame_lift`
produces an étale cover of the parameter scheme with such pairs of
sections.

The proof first treats a map over a base scheme whose restriction above
an open is étale and surjective. Given a test in the base change of the
target, project to the original target and factor through the open.
Pulling the restricted map back along this factorization gives an étale
surjection onto the test. The second projection determines a lift to the
base change of the source by the pullback universal property.

Apply this construction on each member of an étale cover trivializing the
pullback of the outer torsor. The chosen frame gives split coordinates for
the parameter, and `regular_chart` puts the projected coordinates in the
split regular open. The required étaleness and surjectivity come from
[`toralRegularTorsorGraph`](ToralRegularTorsorProof.md). Restrict the
frame along the new surjection and transport the split lift back through
the space chart. The equation for the lift follows from `cover_chart`
and naturality of the base chart. Composing the surjections with the
original covering maps gives the desired covering family.
