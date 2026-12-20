# Removing the first-to-last jump from the datum expansion

For labels $T$ on $b$ slots, `HasInteriorRepetition T` means that two
slots $j<h$ have equal labels and at least one of them is strictly between
the first and last slots. For `sourceLabels S` equality records both the
rank and the cuspidal isomorphism class. A repeated class confined to the
two endpoints is allowed when the predicate fails.

## The sum of the jumps

Fix an inversion numerator for the source labels, an ordered path of
singleton centres, and a smooth compactly supported test function.
For any prefix of length $t<b$, `pathJumpSum_mem_iff` tests membership of
the double sum of path jumps in `intervalGramSpan b (HasCommonDatumClass F S)`.
It proves the same test suffices after setting the first-to-last term to
zero. In the difference of sums every summand vanishes except possibly
that term. `IsInversionNumerator.complete` supplies a dominant numerator
and `IsPathJump.mem_of_extremes` puts that term in the span. The equivalence
then follows by subtraction and addition in the submodule. This argument
allows cancellations among all the retained jumps.

## Consequences

If there is no interior repetition, membership in `joinTargets` forces
every pair to be the first-to-last pair. Applying the same shift to each
summand proves `HasIntervalJumps.of_noInteriorRepetition` with separation
threshold zero and cluster size $1/2$. This includes the empty sums.

For $b>1$, `expansion_of_noInteriorRepetition` assumes split-centre
triviality of the sources and a cuspidal datum section. Using
`cuspidalPairGrowth` and `HasCuspidalPairGrowth.inversion` gives an
inversion continuation. `IsInversionContinuation.expansion` now yields a
regular initial centre, integrability of the initial kernel and membership
of the averaged pairing in the interval Gram span.

`AllInteriorDatumJumps` restricts `AllRepeatedDatumJumps` to data with an
interior repetition, still quantifying over every inversion continuation
and every smooth compactly supported test function. The preceding jump
lemma handles the complement. Thus `residualSpehDatum_of_interiorJumps`
follows from `residualSpehDatum_of_repeatedJumps`. This is a conditional
reduction of the Speh assertion. It does not establish the jump condition
for the interior repetitions.
