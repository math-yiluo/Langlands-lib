# Proof of ordered transfer on both sides of the block exchange

The theorem `orderedSwap` proves `OrderedSwapStatement`. It applies
`orderedLevi` (the proof of `OrderedLeviStatement`) to each presentation
in range and then `swapRealization` (the proof of
`SwapRealizationStatement`) to the resulting operator comparisons. The
private lemmas of the module supply the hypotheses of these two theorems
from `OrderedSwap.Data`, `TemperedInput` and the Aubert family.

## The parity input to the determinant action

`dualDim` evaluates the trace identity `A.C.dual` for conjugate duality at
the identity: a block and its conjugate dual have the same dimension.
Hence the two copies of the bad multiset in the block catalog of a key
have the same total dimension. `detZero` uses this at an even orthogonal
key. There the degree is even, so after reduction modulo two the sum of
the dimensions of the good occurrences vanishes. This is the statement
that the determinant of the all-ones vector `Packet.z` is zero.

`action` applies `residualAction` at a key that satisfies `Outer`, that
is, an even orthogonal key other than split O(0). Its inputs are the
parity identity of `detZero`, regularity of the Haar measure,
multiplicity one, and the hypotheses of `Fibers`: bijective full pairing,
injective connected labels, stability under the twist by the index-two
character and the description of the fibers of restriction. The values
of the index-two character are 1 on the subgroup and −1 off it. The
result is a determinant twist with a determinant action on the packet.

## Residual and tempered rows

`residualCo`: a key is co-tempered exactly when the Deligne factor acts
trivially on each of its blocks (`coTempered_iff_blocks`). The residual
blocks of a presentation are a submultiset of the blocks of the key. The
block representations at different keys are conjugate to the common
field models `A.M.rep`, and conjugation preserves the identity, so the
residual parameter of a co-tempered key is co-tempered.

`tempered`: for a tempered key within the degree bound, `TemperedInput`
gives ECR2 and `TemperedSubset`; injectivity of the map from occurrences
to the support gives multiplicity one.

`blocks`: the ground field identifications of the common field give
`GroundCompatible`, so `starCatalog` supplies the linear independence of
traces. Then `swapLabels`, applied to the exchange in `OrderedData`,
identifies the good occurrences, dimensions and generators and gives
`X.Blocks`.

## The two branches of `OrderedLevi.Row`

The shift `OrderedSwap.shift I` is the identity outside the `Outer` case;
on an `Outer` key it is 1 on the kernel `family.plus` of the determinant
of the good family and the reflection element `(I x h).ε` off it.

* `temperedRow` builds the tempered branch for a tempered key in the
  degree bound, with multiplicity one from `tempered` and, in the `Outer`
  case, the determinant action from `action` and `H.fibers`.
* `assignedRow` builds the assigned branch at a co-tempered key `x`
  from the row `X = U.source x`. The assignment of `X` to the duality of
  the models comes from `U.Assigned` and `H.duality`. Multiplicity one
  and the determinant action are taken on the original tempered key
  `X.swap.original`. In the `Outer` case, equality of the packet groups
  transports `Outer` and regularity of the Haar measure to that key. The
  terminal comparison `H.terminal` on the resulting pairs gives
  `SwapDeterminant.Data`, and `blocks` with `H.rows` gives `X.swap.Blocks`.

`assignedECR` gives ECR2 on the assigned row at every co-tempered key in
the degree bound. The original row has ECR2 by `tempered`;
`endoscopic_of_ordered` with `H.rows` and `H.duality` transfers it to the
endoscopic identity of the row, and `endoscopic_iff_ecr2` converts it to
ECR2 using `U.Assigned`, `U.Star` and `U.Virtual`.

## Assembly

`Parabolic.run` takes the data of `Parabolic` at a presentation, ECR2 at
its residual key and a row for the residual key. The field `countRes`
of the Levi factors is second countability of the residual group; with
the local compactness instances this makes the group σ-compact, so its
Haar measure is regular
(`Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`). Then `orderedLevi` gives `ArthurPresentation` and the
product ECR at the residual key.

In `orderedSwap`, for every presentation `p` of a key in range,
`residualCo` gives co-temperedness of the residual key and the residual
degree bound follows from `residualBound`. `H.operators`, `assignedECR`
and `assignedRow` then feed `Parabolic.run`. This gives the operator
field of `SwapRealization` and the final residual conclusion. For the
pairs field, `H.pairs` gives the matched inductions unchanged. For a
matching one-block presentation `q` of the original key, the equality
`q.residual = Y.swap.original` makes its residual key tempered, and
`Parabolic.run` with `tempered` and `temperedRow` gives the operator
comparison for `q`. Finally `swapRealization` yields ECR2 for all
co-tempered parameters of the group and `SwapAnalysis`.
