# Coefficients of positive auxiliary character sums

`AuxiliaryTraceWeightsStatement` gives a finite product criterion relevant to auxiliary selection in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). It is a deduction using positivity on Hecke corners. Its application to the restricted comparison requires an expansion into the indicated product characters.

Let $V$ be a finite set of places with local groups $H_v$ as in `SquareSelection`. Each has a regular right invariant Haar measure and a designated open subgroup of index one or two. For a finite index set $J$ choose irreducible admissible classes $\pi_{vi}$ of the full groups and complex weights $w_i$. Suppose
$$
 \sum_{i\in J} w_i\prod_{v\in V}\Theta_{vi}(t_v)\geq 0
$$
for every tuple of `IsIdentitySquare` tests. The order means the sum is real and nonnegative. For any $j$, sum the $w_i$ for which $\Theta_{vi}$ and $\Theta_{vj}$ agree on every test supported in the designated subgroup for each $v$. This sum is real and nonnegative. In particular a label distinguished from every other by at least one restricted character has nonnegative weight.

The hypothesis concerns positivity of the whole distribution. Individual traces need no Hermitian symmetry or unitarity. Repetitions with equal restricted characters at every place are counted together. The assertion includes an empty set of places, when it concerns the sum of all weights.
