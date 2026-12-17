# Comparing operators after a finite auxiliary removal

`KPTraceCoverData.removedComparison` proves `RemovedComparisonStatement`.
Work in positive rank with `RealizesTensor` for the given characters,
central measures and normalization constants. Assume the tame unit transfer
and take a `MatchedTensor`. This means the tests have the specified scaled
units off a finite set, satisfy `LocalTest` in that set and have matching
central averages there at every finite place and matching at infinity.

At a finite place $k$ suppose that the $n$-th powers on the linear nonzero
set and the projections on the covering nonzero set are regular semisimple.
At a selected finite place $v$ suppose the tests are scaled factors of an
`IntegralPair`. Assume the same scales give `SelectedAt` for every removal
at $v$, with the supercuspidality flag off. The local result `selectedRemoval`
gives this property for its choice of scales under its character hypotheses.

Use the indicated central cutoffs and suppose the Haar measure on the
linear determinant-norm-one group is the pushforward from the cover modulo
the positive split centre. Then one can choose a removal at $v$ with all
of the following properties.

* Replacing just the two factors at $v$ by those of the cut pair produces
  another `MatchedTensor`.
* The auxiliary weights for every twisted linear model and genuine term
  agree with their uncut values.
* Any two traces satisfying `kpTraceOperatorTrace` for the resulting
  linear and covering cutoff averages are equal.

The last property is conditional on the two operator trace witnesses. It
does not assert trace class or a spectral expansion.

## Proof

`RealizesTensor` gives compact support before removal. Apply `tensorRemoval`
using regularity at $k$. By `selected_update_cut` the change in the scaled
factors is precisely the one required by the support conclusion.
`MatchedTensor.update` uses the selected matching at $v$ and leaves the
other places unchanged. This allows a second application of tensor assembly,
so the removal gives both rational support conditions for the modified
tests. `RealizesTensor.comparePower` now compares the operators and
`KPTracePlace.Removal.weights` proves the local weight equalities.
