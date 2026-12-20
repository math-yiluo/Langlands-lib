# Ordered profiles and the sum of the exponents

`IsOrderedGapProfile L x` requires a weakly decreasing real vector $x$ with
$x_i-x_j\ge 1$ whenever $i<j$ and $L_i=L_j$. For a packet evaluation at $s$
and such a profile for its source labels, `HasDatumPacketEvaluation.ordered_bound`
proves
$$
 (\forall i,\;p(x_k-x_i)\le r)\quad\Longrightarrow\quad 2p\operatorname{Re}s_k\le r
$$
for any real $p,r$ and any slot $k$. The profile need not be centred.

The proof uses the initial pairing and the continuation from cuspidal
pair growth. For $q>0$, project $(1+q)x$ to the weighted centre hyperplane
along the diagonal. Take the regular initial plane with all ordered gaps
larger than $1+q$. On the segment between these planes, every same-label
gap stays at least $1+q$. `HasDominantBounds.regular_segment` applies
`HasDominantBounds.cancel` with an empty set of retained factors. The real
part gives a lower bound of $q$ on the norm of each denominator factor.
Thus the grouped pairing is unchanged by the shift, by
`HasRegularPlaneSegment.entry_eq`. On the projected plane, `groupedEntry_growth`
and `slope_le_of_gramGrowth` give the bound with $(1+q)r$ on the right.
The proof then takes the limit as $q$ tends to zero from above.

`HasDatumPacketEvaluation.sum_eq_zero` gives $\sum_i s_i=0$ in $\mathbb C$.
By `HasDatumPacketEvaluation.planes` and `sum_eq_zero_of_separated`, every
real vector of the weighted centre space has unweighted sum zero. Thus the
entire complex initial parameter has sum zero. The averaged pairing is
invariant under constant translations in its first argument. If the
evaluated sum were nonzero, one-dimensional character separation would
therefore separate the whole Gram kernel, contradicting the evaluation by
`of_mem_evaluatedGramSpan` with the impossible single-interval condition.
