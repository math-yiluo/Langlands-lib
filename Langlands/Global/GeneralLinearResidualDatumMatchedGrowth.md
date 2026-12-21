# Growth controlled by unit walls through the packet exponent

For an exponent vector $s$ and source labels $L$, `IsMatchedGapProfile`
requires a weakly decreasing real profile $x$ with $x_i-x_j\ge 1$ whenever
$i<j$, $L_i=L_j$ and $s_i-s_j=1$. The last equality is complex.
`HasDatumPacketEvaluation.matched_bound` proves that for such profiles,

$$
   2p\operatorname{Re}s_k\le r
   \quad\text{if}\quad p(x_k-x_i)\le r\text{ for all }i.
$$

This is a refinement of `ordered_bound`. For $q>0$, centre the heights
$(1+q)x$ and take a sufficiently separated initial plane for the Gram
identity. On the centred plane all the required gaps are at least $1+q$.
Apply `HasDominantBounds.exists_gram_of_segment` with the submodule
`gramGrowth` at rate $(1+q)r$. This submodule is invariant under translation
of the second argument. For the regular coefficients on the segment,
`groupedEntry_growth` applies since centring leaves the pair differences
unchanged. The resulting Gram form retains the exponential evaluation,
so `slope_le_of_gramGrowth` gives the inequality with right side $(1+q)r$.
Let $q$ decrease to zero.

## A sufficient condition for the full interval

If one adjacent pair has complex difference unequal to $1$, take $x_i=-i$
through the first member of the pair and $x_i=1-i$ afterwards. The only
tie lies at that pair. The new estimate with $p=1,-1$ then gives
$2|\operatorname{Re}s_k|\le b-2$ for every $k$.

Consequently if this bound fails anywhere, every adjacent complex
difference is one. Subtracting `intervalExponent` gives a constant vector,
whose sum is zero by `sum_eq_zero` and `sum_intervalExponent`. Thus
`interval_of_large` gives the full centred interval in its original order.
For $b>1$, `speh_of_large` now follows from `speh_of_interval`. This
criterion leaves open the case where all exponents satisfy the bound.
