# Discrete

Orthogonality at the last step and a finite bound on the number of steps.
The dimension in the descent argument is a natural number. No well-order on real
depths is used.

## Declarations

- [`HasArcs`](Discrete.lean#L19) — Every nontrivial segment contains a continuous injective arc. Only the inclusion is used, so this works with a larger convex hull as well.
- [`LocallyFiniteSupport`](Discrete.lean#L23)
- [`vanishes_on_segment`](Discrete.lean#L26)
- [`separated_of_convex`](Discrete.lean#L39)
- [`terminal_by_initial_dimension`](Discrete.lean#L52) — Consider the run continued by the identity once support dimension is zero.
- [`refinement_to_initial`](Discrete.lean#L67)

## Direct inputs in this proof

[Naturality](Naturality.md)

## Used in

[Actual Arc](ActualArc.md), [Assembly](Assembly.md), [Finite Cells](FiniteCells.md), [Strata](Strata.md)

[Lean source](Discrete.lean) · [Compact induction theorem](../CuspidalInduction.md)
