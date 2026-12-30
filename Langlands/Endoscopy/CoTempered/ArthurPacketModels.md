# The regular operators of a packet stage

`PacketCoordinates.ArthurLines.models` constructs `Presentation.ArthurModels`
for a packet presentation obtained by `LiftData.stage`. This construction
relates the regular normalized Weyl operators in `ArthurPacketOperators`
to the self-intertwiners in `PacketStage`. It works for any choice of
splitting and keeps the original section values.

`ArthurLines` consists of a nonarchimedean group structure and, for each
residual class, a `GenericRealization` of the normalized operators together
with `ArthurOperatorData` for its lifts, scalars and families. These are
the operator inputs of the unpaired comparison, without a choice of an
opposite parabolic model.

For a normalizer element $(s,w)$ the definition `ArthurLines.action` uses
the lift, Arthur section, scalar and regularity data at $w$. It reads the
sections by `GenericModel.toD`, with inverse `GenericModel.fromD`. These
maps preserve the underlying functions. After the normalized operator it
applies the original extension at $w$ and the residual component $s$.
To check the action formula, represent $(s,w)$ by a word, use the defining
agreement of `PacketCoordinates.Action` with the packet self-map on that
word, and apply `GenericRealization.normalized_eq`.

This gives a regular action at every class and normalizer element of the
stage. Equality of parabolics follows from the membership equivalence in
`GenericModel`. The coordinate equivalence on inducing vectors is the
identity. In particular, changing the summand embeddings does not change
the regular actions used in this construction.
