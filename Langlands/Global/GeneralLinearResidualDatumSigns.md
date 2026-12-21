# Strict signs and positions of matching unit walls

`HasDatumWallIn L s U` means that there are $i<j$ in $U$ with
$L_i=L_j$ and $s_i-s_j=1$. For an interior slot $k$ of a packet
evaluation, `HasDatumPacketEvaluation.wall_dichotomy` proves that
at least one of the prefix through $k$ or the suffix from $k$ contains
such a pair for the source labels.

The key is `strict_at_extremum`. Suppose $x$ is a matched gap profile,
$p(x_k-x_i)\ge 0$ for every $i$ and at least one inequality is strict.
Use the vector $y=p(b e_k-\mathbf 1)$ in `matched_positive`.
Its pairing with $x$ is $\sum_i p(x_k-x_i)>0$. Permuting the profile
cannot increase this pairing, since its sum stays fixed and the term
$p x_k$ was maximal. The resulting strictly positive pairing with
$\operatorname{Re}s$ reduces to $b p\operatorname{Re}s_k$ by
`HasDatumPacketEvaluation.sum_eq_zero`.

For a proper prefix without a matching unit wall, take
$x_i=-\max(i-k,0)$ and $p=1$. All required gaps are at least one and
some slot lies strictly below $x_k$. This proves
`pos_of_no_prefix_wall`. For a proper suffix without a wall,
$x_i=\max(k-i,0)$ and $p=-1$ give `neg_of_no_suffix_wall`.
At an interior slot the two strict signs are incompatible.
