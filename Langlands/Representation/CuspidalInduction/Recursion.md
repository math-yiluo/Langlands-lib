# Recursion

Depth and projection data of the recursion with the auxiliary cuts
allowed to vary at each step. Comparison does not require the two lists
to agree or even to be nested.

## Declarations

- [`StageData`](Recursion.lean#L19)
- [`Next`](Recursion.lean#L28) — At dimension zero continue constantly. In positive dimension take the least trial level and its purification, with any carrier list for the result.
- [`Linked`](Recursion.lean#L33)
- [`Linked.compare`](Recursion.lean#L40)
- [`Linked.next`](Recursion.lean#L53)
- [`parallel`](Recursion.lean#L71)

## Direct inputs in this proof

[Common Cuts](CommonCuts.md)

## Used in

[Extra Depths](ExtraDepths.md)

[Lean source](Recursion.lean) · [Compact induction theorem](../CuspidalInduction.md)
