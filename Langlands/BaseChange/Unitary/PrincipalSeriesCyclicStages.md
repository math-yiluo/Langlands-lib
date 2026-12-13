# Cyclic stages for a triangular Jacquet basis

This module gives a linear algebra criterion for the permuted grading used in the twisted formula of Labesse (1990), Proposition 7′. It starts with an ordinary filtration with Weyl character quotients and one lift per label lying in the upper step and outside the lower step. The cyclic generator must permute these lifts exactly in the Jacquet module.

`hasPermutedJacquetGrading_of_filtration` uses a coordinate on each one-dimensional quotient. Subtracting a multiple of the corresponding lift moves any vector in that step into the preceding step. Induction shows that the lifts span, and the trace formula at the identity gives their number as the dimension. The same coordinates prove triangularity for the torus in the original order.

For a permutation $s$ of period dividing $d$, `cyclicStage` assigns to $i$ the sum of the positions of $s^k i$ for $0 \leq k < d$. This number is invariant under $s$. If a torus operator has a nonzero off-diagonal coefficient from $i$ to $j$, the intertwining identity gives the same coefficient from $s i$ to $s j$ for the transformed torus operator. Every translated pair is strictly ordered. Summing yields a strict inequality of stages. Thus `hasPermutedJacquetGrading_of_basis` needs no invariance of the original ordering.
