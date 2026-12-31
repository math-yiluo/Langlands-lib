# First Cell

First cells and a finite subdivision of a closed segment. Keep the
starting point in the first-cell function. Only for simplices and a vertex
will it be necessary to prove independence from that point.

## Declarations

- [`advances`](FirstCell.lean#L18) — A common first open subsegment from a to each of y and z, with b lying on its closure.
- [`FirstCells`](FirstCell.lean#L23) — Straight segments satisfy this relation with the parameter Y taken to be points, and faces compared via the carriers of the points.
- [`FirstIdentity`](FirstCell.lean#L29)
- [`Consistent.first_rule`](FirstCell.lean#L32)
- [`first_iff`](FirstCell.lean#L36)
- [`betweenCells`](FirstCell.lean#L59) — A cell lies between two others if the incidence is witnessed by actual points. This avoids choosing barycentres to test a geodesic.
- [`descend_cells`](FirstCell.lean#L62)
- [`pullback_cells`](FirstCell.lean#L76)

## Direct inputs in this proof

[Detection](Detection.md)

## Used in

[Consistent Step](ConsistentStep.md), [Refinement](Refinement.md)

[Lean source](FirstCell.lean) · [Compact induction theorem](../CuspidalInduction.md)
