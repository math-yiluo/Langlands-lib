# Isolating one cuspidal class using a removable place

`KPTraceCoverData.auxiliaryIsolation` proves `AuxiliaryIsolationStatement`.
Assume rank at least two, `RealizesTensor`, `AuxiliaryConditions` and
`MatchedTensor` on the union of the finite set $S_0$ with all infinite
places. Assume spherical orbital transfer and tameness at every finite
place outside $S_0$. Use the specified cutoffs, compatible Haar measures,
nonzero finite right-invariant quotient measure and outside uniformizers.
Fix an ordinary index `idx : kpTraceLinearIndex r S₀` and a pairwise
orthogonal family of irreducible subrepresentations whose closed span
is the discrete part of the right action on the covering quotient.

There are operators $A,T$ for the two original averaged tests, satisfying
`kpTraceLinearOperator` and `kpTraceTensorOperator`. The covering sum
`CompressionSum` with coefficient one converges to
`linearClassWeight A idx.val`. Its indices are the members of the family
selected by the tame Satake fibre of `idx` and the covering central
character $\Omega$.

## Proof

* `MatchedTensor.words` passes from matching of single-place words to
  matching of an arbitrary ordered insertion. Enlarge the exceptional set
  by the finitely many places occurring in the word. On those new places
  `wordFactors` supplies the test function properties and the finite match
  after central averaging. All other coordinates are unchanged.
* `RealizesTensor.matchedOutsideWords` applies this to the standard
  covering Hecke tests. As in `RealizesTensor.matchingWords`, the tail
  factors form spherical pairs by `TameOutside.sphericalPair`, and
  `tameWordMatch` uses spherical orbital transfer on each pair.
* `auxiliaryWordOperators` now gives equal traces for every word. The
  linear and covering operators have the required fixed vectors outside
  $S_0$ because the original tail factors are scaled units. Applying
  `tensorCentralIsolation` with real parameters zero and coefficient one
  gives the compression sum, as in `RealizesTensor.isolate`.

The support and supercuspidality assumptions used here are those of
`AuxiliaryConditions`. The use of `auxiliaryWordOperators` allows the
regularity of powers to be imposed separately from the auxiliary removal.
