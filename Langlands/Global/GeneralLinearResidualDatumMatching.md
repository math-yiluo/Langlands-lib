# Matching inversions at a packet evaluation

`MatchesDatumWall L s w j h` records the necessary gap conditions for an
inverted term to survive the translation tests. Here $w$ takes a source
slot to its target slot. The source satisfies $j<h$, $L_j=L_h$ and
$s_j-s_h=1$. The target satisfies $w(h)<w(j)$ and $s_{w(h)}-s_{w(j)}=1$.
The target labels need not agree in this definition.

`HeightIntervalChart.planeEntry_separating_right` uses `weylHeightTest_conj`.
With $\tau=w^{-1}$, the parameter in the second argument after conjugation
is $-\overline{z\circ\tau}$. Its gap at $(w(h),w(j))$ is one on the source
wall $z_j-z_h=1$. If the evaluated parameter has another gap, the translation
from `exists_pair_shift` separates this integral in the second argument.
`IsPathJump.mem_of_matching` combines this test with `IsPathJump.separating`
in the first argument and `IsInversionNumerator.dominantEntry_eq_sum`.
It proves membership in a submodule containing all separated kernels once
the individual matching terms belong to it.

`HasDatumPacketEvaluation.gram` chooses a continuation with individual
inversion cone bounds and uses the ordered path to test the Gram form in a
submodule. `matching_obstruction` applies this to the evaluated interval
span. The extreme jump is already in the interval span. For other jumps,
`IsPathJump.exists_remaining` removes the terms that shift directly inside
the inversion cone. If every matching term could be so removed, the
remaining matching coefficients would vanish. `of_mem_evaluatedGramSpan`
would then force Speh shape. Thus failure of Speh shape implies the existence
of an interior matching inversion that fails `AllowsPairShift`.
