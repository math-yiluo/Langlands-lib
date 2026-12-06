# Trace restriction for the single-place rank-two Harris group

The multiplier-one part of a rank-two packet representation has two
orthogonal Hilbert summands exchanged by the negative-multiplier swap.
The theorem chooses the closure of one irreducible compact-finite summand
and uses its multiplier-one action.

On a test vanishing off the multiplier-one subgroup of the norm-one group,
the full trace is the sum of the two restricted traces by
`harrisMultiplierOneTraceSplit`. Conjugation by the swap preserves the
pullback of the supplied Haar measure by
`measurePreserving_harrisRankTwoMultiplierOneSwap`. This follows by viewing it on the
norm-one group as left and right translation and transporting the measure
identity through the subgroup inclusion. The swap gives mutually inverse
bounded maps between the summands. Rectangular trace cyclicity and change
of variables express the second trace as the trace on the chosen summand
against the conjugated test.
