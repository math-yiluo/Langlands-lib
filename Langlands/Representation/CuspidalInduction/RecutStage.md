# Recut Stage

Transport an entire stage to extra cuts of the current grid. At a
top point the old and refined cells have the same set of flat models.
In particular the propagation condition survives without any new label.

## Declarations

- [`Grid.Finer`](RecutStage.lean#L18)
- [`recut`](RecutStage.lean#L29)
- [`dim_recut`](RecutStage.lean#L49)

## Direct inputs in this proof

[Canonical Cut](CanonicalCut.md), [Refined Top](RefinedTop.md), [Step Map](StepMap.md)

## Used in

[Recut Matches](RecutMatches.md)

[Lean source](RecutStage.lean) · [Compact induction theorem](../CuspidalInduction.md)
