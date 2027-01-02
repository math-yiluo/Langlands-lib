# Purifying the system

Let $G$ be a Hausdorff totally disconnected topological group acting by
continuous translations on the point space. Assume all compact levels have
invertible pro-order in the coefficient field, [the plane properties](Planes.md)
hold, and the old strata have whole faces. Given a finite equivariant
[system](../LocalCenter/System.lean#L11) at $b$, $s<b$ and an old grade
$n$, `System.purify` is a system at $s$ with $b$ prepended to the list of
past cuts. Its selections are exactly [`pureAt`](Criterion.md), with both
tests made at the same old incident cell. By construction the new cuts
affect the grid on which face relations and constancy hold.

* `pureAt_le_float` uses the old face inequality followed by
  [`Sel.up_mono`](../LocalCenter/Selection.lean#L79) and
  [`Sel.up_trans`](../LocalCenter/Incidence.lean#L67). In `purify_le` this
  gives pointwise refinement of [`floatLT`](../LocalCenter/Float.lean#L92).
  Finiteness follows from finiteness of the latter.
* `pureAt_moves` transports an incident cell using continuity of translation,
  the plane using the grid, and selection using
  [`Sel.Moves.up_imp`](../LocalCenter/Transport.lean#L83). Conjugation carries
  each nonzero radical-fixed vector to one for the transported radical.
  Inverse translation gives the converse.
* `pureAt_face` realizes an arbitrary selected class at the coface as an
  atom in a smooth representation. The coface group fixes the face point.
  Equivariance of the [evaluated cut](Cut.md) therefore enlarges centrality
  of the face action to this group. The atom lies in the coface range,
  hence also the face range by `evaluated_face`. Use
  [`Sel.up_atom_iff`](ReadAtoms.md) and transport back along the copy
  isomorphism. This gives the face axiom on classes. The resulting system
  has constancy on cells by `System.constant` in the floating module.

`purify_support_le` holds for every grade. For positive $n$ and pure
propagation of the old system, `PurePropagation.purify` and
`PurePropagation.purify_support` give propagation and equality of classwise
support with the union of the closures of the old supported grade-$n$
cells, using the [Levi comparison and lift](Across.md). The propagation
conclusion applies at every positive-dimensional new cell.
