# Three inducing blocks in an evaluated packet

`HasDatumPacketEvaluation.speh_three` proves residual Speh shape for the
three cusp forms twisted by the evaluated exponent. The hypotheses are
precisely those of a packet evaluation for three slots. The proof works
with that evaluation throughout.

`HasTwoTripleGaps` records that at least two of the three ordered pairs have
complex gap one. Suppose Speh shape fails. By `matching_obstruction` an
inversion matches a source wall and a reversed target wall and fails the
direct shift test. On three slots a permutation interchanging the two
specified positions satisfies `AllowsPairShift`, as the inequalities in
`shift_of_swap_three` show. Thus the matched source and target pairs are
distinct, proving `HasTwoTripleGaps`.

`triple_chain` uses `sum_eq_zero` and the endpoint estimates. Two gaps
starting at slot zero would give real part $2/3$ there. They exhaust all
unit gaps, so `common_first_bound` gives the conflicting upper bound
$1/2$. Two gaps ending at slot two similarly give $-2/3$, in conflict with
`common_last_bound`. This leaves the consecutive gaps. Their equations and
the complex sum determine $s=(1,0,-1)$.

If the labels are not all equal, either $(1,0,0)$ or $(1,1,0)$ separates
every ordered equal-label pair by one. `ordered_bound` would give
$2\operatorname{Re}s_0\le 1$. The labels therefore agree. The exponent
is the ordered length-three centred interval, so `HasCommonDatumClass.speh`
proves the claimed shape.
