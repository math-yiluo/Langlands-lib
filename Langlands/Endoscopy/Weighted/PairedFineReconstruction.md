# Fine traces from the two ordinary counts

`FaceTraces` specializes the trace data of `FineStableReconstruction` to the trivial induction at a Levi $L$. It requires the lower twist subgroup $V$ and the refining ambient subgroup $U$ to be the neutral subgroups of the fixed centers at the bottom and at $L$, respectively. Its `value` is the fine trace at the whole root set of $L$.

## One side

The eligibility condition on a root subsystem is equivalent here to admission by the cut. In fact $U$ has finite index in the fixed center at $L$, and the latter is contained with finite index in the center at every admitted subsystem. This gives `eligible_iff`, including eligibility of the original root set at $L$.

Suppose the residue size parameter $q$ is nonzero and both the ordinary counts and the decomposition of the coarse traces into fine traces hold at the given degree parameter $d$. At each eligible subsystem the reconstruction theorem recovers the ordinary entry from the fine trace divided by its node scale. Eligibility passes to the children. Triangular inversion therefore identifies the normalized fine trace with the stable recursion. `value_eq` multiplies back by the nonzero scale at the original root set.

Let $P$ be a center presentation realizing the fixed centers of these cuts. Write $a$ for the nonzero scalar of the trace data and $W$ for its twist group containing $V$. For a subgroup $K$ with nonzero index in the projected saturated lattice $H_L$, the normalization `factor` is

$$b=\frac{a}{[W:V][H_L:K]}.$$

Here the second index is the relative index of $K$ in $H_L$, so it uses $K\cap H_L$ if needed. The two remaining center indices in the node scale are exactly the component orders by `components_eq_neutral`. Thus `fine_count` expresses the fine trace as

$$b\,q^{d|\Phi_L|}\,\operatorname{traceScale}_P(K,L)\,S(L),$$

where $S(L)$ is the stable value of the given ordinary table.

## The paired interval

A `TracePair` uses the two center systems of the paired splitting in an invariant frame. Each side has its own ordinary counts and decompositions. For the common lattice given by the intersection of the two projected equation lattices, commensurability and the saturation indices imply that the two factors $b$ are nonzero. `Compatible` requires equality of these factors. Given this condition, equality of the two fine traces at each original root set, the ordinary counts, the decompositions and $q\ne 0$, `matches_of_counts` applies the one-sided formulas and `matches_of_fineCounts` to obtain matching on the full interval. The trace data, counts, decompositions and comparisons are inputs to this argument.
