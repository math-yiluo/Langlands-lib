# Ramified cancellation on the measured faces

The cancellation argument of Waldspurger §5.4 uses integral adjoint
conjugation on the representatives of the Lie integrals. Here the rows
are those induced by `CoverCells.Heights.Measures` on the representatives
of `CommonLift`. Their factor is `J.lieFactor C₁` on every face.

`readPinned` inverts the composite of the twist isomorphism and the
embedding in the face on its image, with zero elsewhere.
`readPinned_point` proves that each row point recovers the corresponding
`J.point`. Thus the representatives of the measured row give exactly the
rational orbit representatives in `J.reps`. The multiplier is evaluated
on this very pinned class.

`PinnedChanges` requires transport of measured terms for pairs related
by ambient integral torus conjugation modulo the rational image of the
cover. For a detecting element, `cancels_at` uses this hypothesis and
`ambient_row_cancels_of_levi` to prove `LieDescentRow.Cancels` with the
original measures and scalar. The proof identifies the factor functions
pointwise using `readPinned_point` before applying that criterion.

`pinned_cancels` supplies the detecting element from `CommonPinnedAction`
when the placed parameter is ramified, its class matches the chart, and
the pinned cover, face and integral torus data are given. In particular,
the condition on term transport is geometric and involves no assumption
of vanishing of a weighted sum.
