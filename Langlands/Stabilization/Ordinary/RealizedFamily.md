# Common levels for ordinary transfer

`RealizedLevels.Common` compares two families of projected tests attached
to `D : TransferData T` for an ordinary transfer setup `T`.
Fix a source component `i` with central datum `A`
and the designated auxiliary component `T.aux.index` with central datum `B`. The two groups use
their respective transfer levels and central characters.

The results are conditional on `RealizedLevels.Comparison` for each
component. For the given levels and character this means `Matches` and
`ArchFits` for the component, together with `FitsStatement`,
`CoverageStatement`, `EnlargementStatement` and `LevelsStatement` for
the group. These are the four propositions of `RealizedLevels`. This
module combines them using the exceptional set and integral models in the
ordinary transfer datum.

## Simultaneous coverage

A `Pair` consists of a level `P.src` of `A` and a level `P.tgt` of `B`
with the same finite place set, containing `D.exceptional`. Both have
`OutsideFits` for their own local levels. The place set contains all
infinite places by admissibility. `pair_at` produces a pair at any finite
set containing `D.exceptional`. It applies `LevelsStatement` twice, using
the integrality fields of `D.good` and the goodness of both families of
tests outside `D.exceptional`. For the auxiliary group `Target.good_iff`
converts the goodness hypothesis to the one on the tests of the levels.

`source` and `target` are the two linear realizations into `P.src.space`
and `P.tgt.space`, with the latter using the original target coordinates.
For any finite set `E` and finite families of norm-one tests on the two
components, `covers_finite` gives one pair with place set containing `E`
where all their central projections are adelic extensions of realized
tensors. The tensor can depend on the test. No matching assumption on the
two families is involved.

Indeed, `Comparison.threshold` takes the union of the thresholds of
`CoverageStatement` for a finite family. A pair at `D.exceptional`
supplies the initial outside levels for that statement. Apply `pair_at`
again to the union of both thresholds with `E` and `D.exceptional`.
`TargetLevels.ofLevels` restricts the resulting auxiliary tensors to the
designated summand. By `Target.realize_ofLevels` this preserves their
values on the component of `B`, including after adelic extension.

## Passage to projected transfer

`source_lift` and `target_lift` show that enlarging by local units
preserves both common norm-one lifts whenever the place sets of two pairs
are nested. All added places are good because the smaller set already
contains `D.exceptional`. The proof applies `RealizedLevels.lift_transition`
and `Target.lift_transition`. The auxiliary `targetLift` transports the
input along the equality of place sets, so that both sides use the source
place set as their index. The proof eliminates those equalities before
applying the target formula.

For a fixed linear map `φ` on the auxiliary norm-one space, evaluate the
target by `φ` after `targetLift`. Suppose each pair has a set of rows
satisfying `ProjectedTransfer.Compatible` for `source` and that evaluation.
Then `family` gives `ProjectedTransfer.Levels` with these rows. The
compatibility of rows is a separate assumption. `enlarges` follows from
`Levels.enlarges_of_lift` and the two lift identities. Taking a pair at
the union of any two place sets proves `directed`. Applying simultaneous
coverage to one source test and the zero auxiliary test proves `covers`,
the full `Levels.Covers` property for the component `A`.
