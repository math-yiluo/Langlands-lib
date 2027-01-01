# Matching pairs at a reference Levi position

A transported target test can be a different lift of the same source
from the one chosen by `finiteLift`. In the proper case,
`ProperLift.fullPairs` takes the entire submodule `insertedPairs` as
its index type. This is the span of pairs inserted from locally matching
blocks at the places added to the original set. Both projections are
fixed across all stable indices.

The construction uses a `ProperProduct` with its local transfer,
realizations, toral image conditions, target coverage and stable tensor
identity, together with source coverage, measures and independence on
finite tests. `inserted_covers` gives a generator over each finite
source function, so the source projections span the required space.
`Realizes.properPairs` gives the equality of stable evaluations when
the enlarged image agrees with the specified product index.

`ProperProduct.inserted_finite` uses `LocalLabels.inserted_mem` for
both coordinates of every generating pair. The original set contains
the archimedean places. Induction over the span then proves finiteness
for every pair in the submodule. The resulting `full_finite` applies
to all sources and all targets. Given `HasRow` for a transfer vector,
`full_realizes` evaluates the defining `AddedRow` identity at the pair
itself.

`ProductLift.fullPairs` uses this construction for proper positions
and the diagonal family of finite tests for distinguished positions.
The corresponding finiteness and transfer results in the distinguished
case follow from membership and `direct_realizes`. These are derived
constructions on the linear rows of `ProperProductRows` and
`LeviProductLevels`. Choosing a map into this family under a change of
Levi position is a separate problem.
