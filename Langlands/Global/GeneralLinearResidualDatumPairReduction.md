# Pair growth and jumps for repeated cuspidal labels

`residualSpehDatum_of_growth_and_repeatedJumps` derives
`GeneralLinearResidualSpehDatumStatement` under two hypotheses over all
number fields in the statement. Both hypotheses are internal to this
form of the contour argument of Mœglin–Waldspurger, *Le spectre résiduel
de GL(n)*, §§II–III.

* `HasCuspidalPairGrowth` asks for `HasPairArchimedeanGrowth` for each
  pair of cuspidal operator realizations trivial on the split centre.
  The choices of real and complex units may depend on the pair. With
  these choices the normalized compact evaluations on the relative line
  must have right quotient growth for all the presentations specified by
  `HasStandardBlockSwapArchimedeanGrowth`.
* `HasRepeatedDatumJumps F a` concerns a datum of total rank $a+1$
  with $b\ge 3$ blocks and at least two equal positive-rank cuspidal
  classes. For each section and coroot chart one takes any continuation
  with separate inversion numerators and simultaneous agreement on the
  sufficiently separated initial planes. Given a smooth compactly
  supported test function, there must be a separation threshold $A$ and
  a size $0<\eta\le 1/2$ such that on each corresponding ordered path
  the total residue sum lies in `intervalGramSpan b (HasCommonDatumClass F S)`.
  This condition allows cancellation among the jumps.

## Proof

The equal-rank specialization of the growth hypothesis supplies the
line continuation by `HasPairArchimedeanGrowth.continuation`. For
ordered pairs of slots, take the second realization to be the dual of
the second inducing factor. It is still trivial on the split centre.
`HasPairArchimedeanGrowth.clearing` then gives `HasOrderedPairClearing`.
Its `initial` theorem constructs the inversion products, and
`HasInitialInversionProducts.continue` yields a common continuation.

For higher data, `IsInversionContinuation.expansion` combines the
imaginary plane with the jumps. When the labels are injective the
residue sum vanishes by `HasIntervalJumps.of_injective`. In the other
case the second hypothesis applies to the continuation just constructed.
This gives `HasHigherDatumContourExpansion`. Together with the equal-rank
continuation it supplies both premises of
`residualSpehDatum_of_averagedPairings`. The growth and repeated-label
jump hypotheses themselves are not proved here.
