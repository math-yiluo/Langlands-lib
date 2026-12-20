# Coordinate bounds from matched unit gaps

`HasMatchingGapBound L s k p r` requires that for every `MatchesDatumWall`
with source pair $j,h$ and permutation $w$, all real vectors $x$ with
$x_j-x_h=1$ satisfy
$$ p(x_k-x_{w^{-1}(k)})\le r. $$
For a packet evaluation with more than one slot and $r\ge 0$,
`HasDatumPacketEvaluation.matching_bound` deduces
$2p\operatorname{Re}s_k\le r$ with the source labels of the datum.

For the translation by $-pt e_k$ in both arguments of a Weyl term, the
norm of the height test acquires the factor
$\exp(pt(x_k-x_{w^{-1}(k)}))$, where $x$ is the real part on the whole
plane. `planeEntry_growth` uses the integral norm inequality and the
constant norm of the original height test along this plane. The grouped
estimate uses polynomial coefficient bounds to justify first splitting
the integral into individual terms. On the imaginary plane the resulting
rate is zero. On a jump, `IsPathJump.mem_of_matching` reduces the test
to the displayed hypothesis, allowing separated kernels. The result
follows by `HasDatumPacketEvaluation.gram` and `slope_le_of_evaluatedGramGrowth`.

If all ordered unit gaps of $s$ start at $k$, then $j=k=w(h)$ and the
real difference in the condition is one. This gives `common_first_bound`,
$\operatorname{Re}s_k\le 1/2$. When all end at $k$, use $p=-1$ to obtain
`common_last_bound`, $\operatorname{Re}s_k\ge-1/2$. Both hypotheses test
all ordered gaps, including those between different labels.
