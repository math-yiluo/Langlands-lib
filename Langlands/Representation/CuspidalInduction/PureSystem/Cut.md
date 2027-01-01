# Evaluation at a prescribed grade and at the evaluated top

`System.cutAtGrade` supplies [cut data](../CutStep.lean#L19) for any smooth
representation and old grade $n$. The regions are indexed by the range of
the old cell map, so local finiteness follows from the strata. A
`GradeOffer` consists of a point of grade $n$ and a plane offered on its
old cell. Multiple indices for the same cell are permitted. The stalk is
the [evaluated selection](ReadSystem.md) at a representative, independent
of that representative by constancy. Face absorption follows from range
inclusion, and the grid transports offers with both radicals.

`evaluate` identifies the action of `pureAt` with `CutStep.purified`.
Use [`ProjectorComparison.uniqueEvaluation`](../ProjectorComparison.lean#L128)
on the central action. For an atom, `Sel.atom_iff` converts range
containment into membership of the class. The witnesses of that membership
are exactly an incident grade offer satisfying the
[ordered test](OrderedTest.md). The same offer supplies both conditions.
`evaluated_image` now applies `ProjectorComparison.evaluatedSum` to get the
sum of the old ranges intersected with the corresponding pure spaces.

If old faces are whole, `grade_incident` gives the same set of incident
offers at any two points of one old cell. Refined cells at $s$ lie in old
cells, and the subgroup at $s$ is constant on the refined cell. Thus
[`CutStep.face_new`](../Purified.lean#L79) gives both orders of absorption
for the evaluated operators in `evaluated_face`.

For a [stage](../Stage.lean#L16) whose old operators agree pointwise with
the action, `evaluate_top` uses the grade of the evaluated support and
identifies the action with the result of its [canonical cut](../CanonicalCut.lean#L48).
Indeed an incident witness for the atom forces the old range to contain
that nonzero atom, so the cell belongs to the stage top. In the other
direction, take the base point of the given canonical index and use
constancy there. The same ordered test and uniqueness apply, and
`evaluated_top_image` gives the sum with exactly the canonical indices.
These operator identities do not assert equality of evaluated support
with the classwise union of closures.
