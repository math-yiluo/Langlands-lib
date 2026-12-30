# Ordinary characters of compact double cosets

Let $K$ be a compact open level of a topological group $G$ and $g\in G$. Write $D_K(g)$ for `LevelHecke.heckeOperator` at equal levels. It acts on $K$-fixed vectors by summing $\rho(kg)$ over the left cosets of $K\cap gKg^{-1}$ in $K$. Let $m$ denote their number.

For an admissible complex representation of a locally compact, totally disconnected Hausdorff group with Borel Haar measure $\mu$, `distribution_doubleCosetIndicator_eq_trace_heckeOperator` gives

$$
  \Theta_\rho(1_{KgK})=\mu(K)\operatorname{tr}_{V^K}D_K(g).
$$

This is a derived comparison of two Library constructions. The exact inputs and normalization are as follows.

* `Langlands.Shimura.LevelHecke` defines `HeckeCosets` using `heckeLevel`. By `mem_heckeLevel`, for $k\in K$ its defining subgroup condition is $g^{-1}kg\in K$. This is the definition of `BaseChange.conjIntersectionSubgroup` in `Langlands.BaseChange.DoubleCosetTwistedTrace`. Thus `heckeCosetsEquivConjIntersection` is induced by equality of subgroups inside $K$.
* For every smooth complex representation, `compressedAction_eq_smul_heckeOperator` applies `averageMap_apply_eq_heckeOperator` from `Langlands.Shimura.LevelHeckeAverage` on each fixed vector. The finite orbit means defining the complex average and the characteristic-zero average agree definitionally. Hence the compressed translate acts as $m^{-1}D_K(g)$.
* `BaseChange.twistedDistribution_one` in `Langlands.BaseChange.TwistedCharacter.Basic` gives the ordinary distribution. `BaseChange.twistedDistribution_doubleCosetIndicator` in `Langlands.BaseChange.DoubleCosetTwistedTrace` gives $\mu(K)m$ times the trace of the compression for this twist. The quotient equivalence identifies both indices. The identity coset makes $m$ positive, so the factors $m$ and $m^{-1}$ cancel.
* As a direct check, `trace_heckeOperator_trivial` evaluates the operator on the trivial complex line. Every term of `heckeOperator_apply_out` is the input vector, and the fixed space is the entire line. Its trace is $m$.

These formulas concern the ordinary action, with $g$ in the right-hand position of each product $kg$.
