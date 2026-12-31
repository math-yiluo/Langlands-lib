# Jacquet Ray

Detect a nonzero Jacquet class using increasing compact subgroups.
Only injectivity at the forward crossings is needed for this direction.

## Declarations

- [`shrink`](JacquetRay.lean#L19) — Vanishing after averaging transfers to the smaller subgroup if the test vanishes outside it. Summing over distinct orbit vectors avoids the need for an index normalization or a quotient Haar measure.
- [`eventually_zero`](JacquetRay.lean#L46)
- [`Travel`](JacquetRay.lean#L70)
- [`source`](JacquetRay.lean#L85)
- [`survives`](JacquetRay.lean#L87)
- [`jacquet_injective`](JacquetRay.lean#L100)
- [`impossible`](JacquetRay.lean#L110)

## Direct inputs in this proof

[Orbit Average](OrbitAverage.md)

## Used in

[Normal](Normal.md)

[Lean source](JacquetRay.lean) · [Compact induction theorem](../CuspidalInduction.md)
