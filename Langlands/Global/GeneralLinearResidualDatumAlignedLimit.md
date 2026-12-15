# Recovering the grouped numerator on the closed strip

The residue calculation for the grouped contour in Mœglin and Waldspurger (1989, §III.6) requires evaluating a regular numerator at a pole. The almost-everywhere identity on each integration wall alone does not specify that value. This module derives a pointwise limit from `HasAlignedStripBounds.exists_regular`.

Fix an interval chart $D$. At a point $s$ given by `lineParameter`, `perturbedLine` is the affine line $s_z=s+zv$ with $v$ equal to `blockDirection`. All entries of each interval move together. `restrictBlocks_perturbed` fixes this line. If every selected pair consists of distinct intervals, `alignedPairs_transverse` and `HasTransverseCoordinateLine.factor` give the raw aligned denominator on this line as a nonzero constant times a finite product of factors $z-q_p$. Even when some $q_p$ vanish, a punctured neighborhood of zero avoids all these roots. This proves `eventually_alignedDenominator_ne`.

Assume a smooth compactly supported profile, a chart matching the ranks, `HasAlignedStripBounds` and `HasPermutationCancellation` on an open set $U$, and distinct endpoints in every selected pair. With $Q$ the remaining pole product and $T_i$ the permutation terms, `HasAlignedStripBounds.exists_regular_limit` supplies a regular strip numerator $g$ satisfying
$$
g(w,\zeta)=\lim_{z\to 0,\ z\ne 0} Q(s_z)\sum_{i\in W}T_i(s_z)
$$
for every transverse $w$ and every $\zeta$ in the closed strip. The bound hypothesis places $s$ in $U$, so $s_z$ stays in $U$ for small $z$. The holomorphic extension supplied by `exists_regular` agrees there with the displayed product for all sufficiently small nonzero $z$. Its continuity proves the limit. On every wall the quotient $g/Q$ agrees almost everywhere with `wallPermutationSum`, by avoiding the null sets of the two products as in `exists_wall_sum`. No pointwise regularity of the individual summands at $s$ is assumed.
