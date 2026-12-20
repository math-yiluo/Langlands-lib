# A unit spectral gap at a packet evaluation

`HasDatumResonance L s` means that some pair $j<h$ with $L_j=L_h$ satisfies
$s_j-s_h=1$ in $\mathbb C$. For a datum with more than one slot,
`HasDatumPacketEvaluation.resonance` proves this condition for the source
labels and the evaluated exponent. If the twisted representations fail to
have residual Speh shape, `interior_resonance` gives such a pair involving
at least one interior slot. These conclusions need only the hypotheses
included in the packet evaluation and the bound on the number of slots.

The argument combines the path expansion in `GeneralLinearResidualDatumInversionExpansion`
with the finite differences of `GeneralLinearResidualGramDifferences`.
For a translation by $t(e_j-e_h)$ the height character at $z$ is
$\exp(-t(z_j-z_h))$. One-dimensional character separation supplies a choice
of $t$ distinguishing the evaluation from a wall on which this gap is fixed
at a different value. By `dominantWall_of_crossingChart`, the gap is identically
one on the entire complex integration plane of the jump. The factor therefore
pulls out of the Weyl sum and integral, with a conjugation in the first Gram
argument. This proves `IsPathJump.separating` directly on the grouped jump.

`of_resonant_jumps` chooses the initial pairing of the packet and the
inversion continuation from cuspidal pair growth. It expands the initial
plane as the imaginary plane plus the jumps of the ordered path. The
imaginary plane lies in the interval span with any condition on single
intervals, since its singleton chart has more than one interval. Every
mismatched jump belongs to the enlarged span by separation. Thus it suffices
to place the matching jumps in that span to apply `of_mem_evaluatedGramSpan`.
Choosing the impossible single-interval condition rules out the absence of
matching jumps. Choosing a common datum class as condition and applying
`IsPathJump.mem_of_extremes` gives the assertion about interior slots.
