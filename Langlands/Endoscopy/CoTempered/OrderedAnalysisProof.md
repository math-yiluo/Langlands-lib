# Comparing ordered inductions on an assigned packet family

`orderedAnalysis` proves [OrderedAnalysisStatement](OrderedAnalysis.md).
For the given family `U` it constructs [ChartAnalysisData](OrderedComparison.md)
from `OrderedAnalysis.Data`, using the results in `OrderedAnalysis.Lemmas`
and the packet, endpoint, even action and assignment hypotheses. The
geometric comparisons and operator realizations remain inputs.

The proof retains the duality, the cuts with their original rows, and the
operator realizations in range. At each key satisfying `Outer`, it applies
the second part of `OrderedTerminalStatement` to Haar regularity and the
terminal terms. This gives a terminal determinant pair for every two old
occurrences whose labels differ by the indicated determinant twist.

## Matching the residual occurrences

Let `p` be a presentation at `x`, with row `X`, and let `Y` be the row at
its co-tempered residual key. The degree bound for `p.residual` follows
from `residualBound p` and the bound for `x`. For a presentation `q` at
`X.swap.original` with the prescribed swapped blocks and residual key
`Y.swap.original`, retain the supplied one-block realization of `q`.
It remains to prove [MatchedInductions](SwapRealization.md).

Assignment of `Y` gives an equivalence `e₀` from its old occurrences to
those of the packet at `p.residual`. It respects both labels and pairings.
The proof specializes `Data.pairs` to this `e₀` and its assignment, then
uses the label equality in either comparison. The dual of the given model
at `x` agrees with the dual in `U.J` by `Data.duality`.

* In the [index-two case](OrderedDescent.md), `X.swap.original` is
  tempered and has the same group index as `x`. If this index is `G`,
  use the tempered clause of `PacketInput`. If its degree is smaller,
  use the clause for all parameters at smaller degree. Either clause
  gives operator compatibility. Apply `OrderedDescentStatement` with
  `OrderedImagesStatement` and take the matched inductions from its
  second conclusion.
* In the [connected case](OrderedConnected.md), the rational realization
  is over the field of the operator data. Compose the equality of its
  dual with the model dual and the equality above. Apply
  `OrderedConnectedStatement` with ordinary induction, involutivity and
  the opposite induction comparison. This requires normalization of `q`
  when `p` has one block.

## Normalization on the original side

In the one-block case use the supplied realization of `q`. The second
parts of `OrderedLiftsStatement` and `OrderedNormalizationStatement`
give normalization data and then parabolic data for the chosen reflections.
The key `q.residual` is tempered since it equals `Y.swap.original`. Its
degree is bounded by that of `X.swap.original`, hence by that of `G`.
`ComponentTemperedInput` supplies ECR2 and injectivity of the map from
occurrences to support, which gives multiplicity freeness.

These facts give the tempered alternative of [OrderedLevi.Row](OrderedLevi.md).
Outside the `Outer` case the shift is one. In the `Outer` case the
tempered even action supplies the determinant twist and packet action.
The shift is one on the plus subgroup and the specified reflection
elsewhere. With this row and the parabolic data, `OrderedLeviStatement`
gives an `ArthurPresentation` for `q`.

[GeneralLinear.exists_twists](../Classification/SignedActionApplicationProof.md)
descends the standard twists. The equality of the automorphisms transports
the lift and involution identities to these twists, for which the Arthur
presentation gives the product identities. For each support class `c`,
[arthurPacketRealized](ArthurPacketOperatorsProof.md) gives the unit law,
naturality and composition for the translated unpaired operators. Choose
an occurrence over `c`. By multiplicity freeness every occurrence over
`c` equals this one, so the pairing is constant on the fiber. With ECR2
and the product identities, [leviSignedTrace](../Classification/LeviSignedTraceProof.md)
now gives extension multiplicativity. This completes the laws of
[PacketCoordinates.Normalized](PacketStage.md) needed in the connected case.
