# Local square bounds from weighted quotient orthogonality

`WeightedGram` expresses absolute integrability of the pairwise products $w v_i\overline{v_j}$ and the identity of their integral matrix with the identity matrix. `LocalBessel` requires continuity of the functions and, for every compact $C$, a nonnegative constant $B$ giving
$$
\int_C \left|\sum_{i\in s} c_i v_i\right|^2\,d\nu \le B\sum_{i\in s}|c_i|^2
$$
for all finite sets $s$ and complex coefficients $c_i$.

`localBessel_of_weightedGram` derives this estimate for continuous functions on a second countable topological group with left invariant measure, invariant on the left under a discrete subgroup. For each point assume there is a continuous nonnegative weight on the group, invariant under the subgroup and positive at the point, realizing `WeightedGram` on the discrete quotient with the descended functions. The weight can vary from point to point.

Expanding the squared norm as a double sum, the integral with this weight on the quotient equals the sum of the squared coefficient norms. Choose an open neighborhood on which the quotient projection is injective and the weight is bounded below by $a>0$. By `LeftCosetSpace.lintegral_restrict_le_discreteQuotientMeasure` the weighted integral there is at most the weighted integral on the quotient. This gives the local estimate with constant $1/a$. For nonnegative integrals the estimate passes to subsets and to unions by addition of constants. Compact induction therefore yields the asserted bound, and the proof converts the nonnegative integral to the real integral at the end.
