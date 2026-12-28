# Pullback of the scalar of a change of frame

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), describes the Picard stack by changing
the frame at a marked point. This module gives the compatibility of
[the arrow scalar](FramingAction.md) with pullback, including the
comparison isomorphisms in the pseudofunctor of torsors.

For a commutative square of marks, `FramedTorsor.restrict_frame_smul`
compares translating a frame before and after restriction. It suffices
that the two scalars agree after projection to the coefficient group.
Indeed the isomorphism for iterated base change identifies the two group
points by this projection. The pullback equivalence on torsor points
then identifies the actions. Apply this to the scalar of an unframed
arrow. Translating the source by this scalar makes the arrow preserve
the frames, and restriction preserves this condition. This proves
`FramedTorsor.scalar_restrict`.

For a field-valued parameter and a mark, `RigidifiedRepresentation.label`
assigns a point of the group at the mark to an arrow between the
underlying objects of two framed torsors. It requires no representability
hypothesis. `label_map` uses the projection formula for `frameEquiv` to
verify the scalar hypothesis above. `label_id` and `label_comp` give the
identity and composition laws, with the second scalar on the left.

For arrows between restrictions, `label_pullHom` says that further
restriction along $g$ precomposes the label by $g$. The arrow between
direct restrictions factors through the arrow between iterated
restrictions. Both comparison arrows preserve frames by
[the marked descent formulas](FramedDescentMaps.md), so both labels
are the unit by `label_of_preserves`. The result follows by composition
and `label_map`.
