# Detection by finite transferred tests

For a p-adic field and nonsquare `d`, two points of the norm-one torus
have equal matrix trace exactly when they are equal or inverse, by
`torusTrace_eq_iff` of `TraceTests`. `Normalization.transfer_eq_of_trace`
therefore follows from inversion invariance of the normalized transfer.
In the converse direction `Normalization.trace_separator` takes a compact
clopen neighborhood of one trace avoiding every distinct member of a given
finite set. Its characteristic function pulled back by `traceTest` is
invariant under inversion. Applying `exists_evenSource` with zero reference
test realizes this pullback as a transfer and gives the desired separator.

For a finite set `S` of finite places of a number field, suppose `d` is
nonsquare at each selected place and choose the local normalizations `N`.
`Mixed.finiteTrace` is the tuple of matrix traces on a `LocalRow` in any
finite-coordinate window. `transferredMass N c` evaluates the finitely
supported complex mass `c` on the product of transferred tests. The theorem
`transferredMass_eq_iff` proves that two masses define the same functional
on all pure finite group tests exactly when their pushforwards by
`finiteTrace` coincide. In particular, coefficients add within each class
of independent inversions present in the window, including singleton
classes. No openness, inversion stability or regularity is required here.

The proof uses `finiteTransfer_factorsThrough` coordinatewise and multiplies
local separators in `isolate_finiteTrace`. The abstract lemmas
`sum_eq_of_mapDomain` and `mapDomain_eq_of_separation` explain the two
implications. Equality of pushforwards gives equality on functions factoring
through the map. Conversely, on the union of the two finite supports one can
evaluate a separator of each image point to recover its coefficient. The
latter argument allows a restriction to tests satisfying a predicate, as
long as the chosen separators satisfy it.
