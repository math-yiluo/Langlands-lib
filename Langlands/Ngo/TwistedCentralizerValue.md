# The value of the comparison after outer twisting

This module descends the point formula of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Lemma 2.1.1. The action of the discrete group on
the split group is the lift of an action on the based root datum. The
characteristic map and section are given by a `KostantPair`. Fix a split
comparison extending the regular transport.

For a Lie point and an element fixing its Kostant representative,
`valueInFrame` moves both inputs to split coordinates, evaluates the
split comparison and returns the result to the twisted group. The
criterion `fixed_frame_iff` justifies the input to the split formula.
`valueInFrame_natural` follows by restriction of the two coordinates
and `sectionAt_naturality`. The identity `pinned_sectionAt` gives
invariance under constant changes of frame. `existsUnique_value`
then applies `descendValues` to all restrictions of the input. It
gives a unique group point with the required values in every frame.
