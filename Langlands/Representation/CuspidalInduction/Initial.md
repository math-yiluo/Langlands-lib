# Initial

The initial system on a set of cells. The geometric inputs are group
incidences and a three-factor decomposition along each nondegenerate segment.

## Declarations

- [`Along`](Initial.lean#L19) — The three factors have distinct roles. The first and last lie in the two endpoint groups and the middle one can be used at either end.
- [`along_of_direction`](Initial.lean#L23)
- [`Along.product`](Initial.lean#L35)
- [`face_le`](Initial.lean#L43)
- [`Consistent`](Initial.lean#L51) — The two face relations and the segment identity of Definition 3.4.
- [`consistent_averages`](Initial.lean#L59)
- [`equivariant_averages`](Initial.lean#L72)
- [`initial_nonzero`](Initial.lean#L78)
- [`initial_finite`](Initial.lean#L89)
- [`initial_natural`](Initial.lean#L95)

## Direct inputs in this proof

[Averages](Averages.md), [Full Type](FullType.md)

## Used in

[Detection](Detection.md), [Isotypic Average](IsotypicAverage.md), [Root Products](RootProducts.md)

[Lean source](Initial.lean) · [Compact induction theorem](../CuspidalInduction.md)
