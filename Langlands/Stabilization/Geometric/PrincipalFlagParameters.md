# Principal data and stable parameters at a flag

Arthur, *A stable trace formula I*, §8, (8.1) and the proof of
Proposition 8.1, p. 105, defines the stable weighted integral by
subtracting proper endoscopic terms from the ordinary transferred
integral. This module compares the ordinary term to the measured row
of a Levi and uses that comparison in the recursion.

`PrincipalTest.of_factors` takes a principal arithmetic datum, its
label, a bijection on bounded classes, measurements and pointwise
equalities of normalized factors and ordinary orbital values. Evaluating
at every class in the image of the bijection identifies the transfer
row with the reindexed transfer vector. `Measures.of_row` then provides
the test comparison.

There are two cases for `StableLevel.Coordinate`.

* At the full group, the entry is quasi-split and unramified. We
  require a principal test, a surjective inclusion of the matrix groups,
  and an injective assignment of extension marks from eligible data.
  By `centralImage_of_onto` and `subsingleton_of_centralImage` there
  is at most one eligible mark. The mark assigned to the principal
  index therefore covers every eligible datum. `top_of_marks` builds
  the enumeration and uses `PrincipalTest.atTop` to remove all proper
  correction terms.
* At a proper Levi, `StableValues` specifies a partial parametrization
  at every proper Levi of the level. It requires the stable weight
  to be the recursively defined `stableFunction` on the domain and
  zero off it. For a quasi-split unramified entry on the domain it
  also requires a principal test. `PrincipalTest.ordinary` uses the
  raw families, case membership and conjugacy measure theorem in
  `MeasuredTransfer.factor`. Equality of the transfer factors preserves
  their nonvanishing, so the class bijection restricts to the two
  finite supports. Together with the comparison of ordinary weighted
  integrals this gives the reindexing for the singleton model.
  `StableValues.integral` applies `stable_eq_corrected` on the domain
  and uses the zero convention elsewhere. The selected parameter must
  be present and arithmetically matched to the target. Consequently
  `atAdded_of_arithmetic` gives the required recursive comparison.

`atAdded_of_coordinate` combines these cases. `FlagCoordinate` chooses
the added index in the Levi's own space and checks an auxiliary
predicate after transporting the index by equality of the original
place sets. `entry_of_coordinate` carries the comparison to `FlagEntry`
for either an auxiliary group or the original group, retaining the
predicate on that same index. `OriginalTest.predicate_iff` justifies
the transport by equality elimination.
