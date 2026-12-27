# Specialization of the single-place formulas

Arthur, *A stable trace formula III. Proof of the main theorems*, §2, pp. 22–23, gives the single-place formulas (2.6) and (2.7). The local expansions (3.3)–(3.7) in §3 explain why a difference of weighted integrals, or a stable weighted integral on suitable tests, can have an ordinary or stable Shalika expansion. This module gives a sufficient criterion for extending a **regular** splitting calculation to a prescribed tuple of arguments using such expansions. The criterion and the argument by changing one place at a time are derived here.

For each place let $R_i\subseteq X_i$ be the initial locus, $t_i$ the desired argument, and $D_i$ a vector space of functions on $X_i$ for which vanishing on $R_i$ implies vanishing at $t_i$. `PlaceSpecialization` records this information. `fixed` leaves an argument unchanged. `ofLimit` uses uniqueness of limits along a nontrivial filter containing $R_i$.

For `ofGerm` the argument $t_i$ corresponds to a distribution $\tau$ in the local dual at a filter $L$. A map $r$ labels the regular arguments, and $R_i=r(V)$ for a locus $V$ detecting the local quotient. A function $q$ belongs to `germSpace` if there is a linear form $d$ on the local dual satisfying
$$
q(t_i)=d(\tau),\qquad q(r(z))=d(g(\mathrm{eval}_z))
\quad\text{for }z\in V\text{ sufficiently near the class}.
$$
Here $g$ represents the Shalika germ. If $q$ vanishes on $R_i$, the composite of $d$ with $g$ kills the span of the regular evaluations in that neighborhood intersected with $V$. When the local quotient is finite dimensional, `regularLift` lifts $\tau$ from this span. This proves detection. `ordinary_mem` uses the testwise defining property of the germ. `difference_mem` and `stable_mem` use the expansions proved from `WeightedGermData` and `StableWeightedGermData` respectively, with the prescribed value at $\tau$.

`Separate` requires membership in $D_i$ for each slice obtained by holding all other arguments in $R_j\cup\{t_j\}$. The theorem `specialize` proves equality at $t$ from equality on $\prod_i R_i$ for two such functions. Induct on the set of coordinates already changed to $t_i$. At the next place, detection applies to the difference of the two slices.

For $W_i,O_i\in D_i$, `separate_sum` proves this condition for
$$
\sum_j W_j(x_j)\prod_{k\ne j}O_k(x_k).
$$
Each summand in the $i$-slice is a constant multiple of $W_i$ or $O_i$. The theorems `difference` and `stable` apply `PlaceFactors.DifferenceInput.expand` and `PlaceFactors.StableInput.expand` on the initial product and then specialize. In the invariant comparison only the global **difference** must satisfy the slice condition. Neither separate weighted integral needs to do so.

The results require the indicated regular binary laws, lower comparisons and slice hypotheses. They do not establish the required germ expansions for global slices or assert that arbitrary singular weighted integrals are limits. An argument kept fixed must already be covered by the initial identity.
