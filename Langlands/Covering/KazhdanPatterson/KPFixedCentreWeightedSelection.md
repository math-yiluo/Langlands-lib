# Selecting local types in a weighted trace product

The [weighted product identity](KPFixedCentreNormalizedProducts.md) supplies
one contributing index whenever every target trace is nonzero. The aim is
to make that index agree with the target at several places simultaneously.
These lemmas adapt the method of [finite slices](KPFixedCentreSlicedRows.md)
to this existence question. They do not require positivity of the weights.

`HasKPTypeTests` asks for a local test supported in the allowed set that has
nonzero target trace and kills the wrong types on any specified finite list.
The condition extends to all indices equivalent to a listed representative.
Given detection of a contributing index for every tuple of such tests,
`HasKPTypeTests.avoid` chooses one test at each place and obtains a common
index avoiding all the specified wrong types.

For exact selection `HasKPFiniteTypeSlices` assumes the following property.
Let `s` be a nonempty subset of the finite set `Y`. Fix tests with allowed
support and nonzero target traces outside `s` in `Y`. At some `v` in `s`,
only finitely many incorrect types occur among indices satisfying `A`,
detected by the fixed tests and agreeing with the target throughout
`s` except possibly at `v`. The choice of `v` can depend on the fixed tests.

`HasKPTypeTests.select` proves by strong induction on `s` that one index
matches on `s` and remains detected outside it. At the empty set apply
the tuple detection hypothesis. Otherwise choose `v` as above and add a
test at `v` excluding the finite list. Induction on `s` with `v` deleted
produces an index whose type at `v` must also be correct. Take `s = Y`.

`HasKPWeightedTraceProduct.detect_insert` supplies tuple detection when a
further test at `b` outside `Y` is fixed. It applies
`HasKPWeightedTraceProduct.exists_nonzero` to the tuple enlarged by
`kpInsertTest` and retains the nonzero coefficient and the nonzero trace at
`b` as restrictions on the index. The finiteness hypothesis remains separate
from this argument.
