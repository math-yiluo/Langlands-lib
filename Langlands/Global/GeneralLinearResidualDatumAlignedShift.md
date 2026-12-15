# Moving a grouped permutation sum across singleton poles

This module applies the aligned chart calculation to two contour moves in the interval method of Mœglin and Waldspurger (1989, §III.6, pp. 660–662). Both use `HasAlignedStripBounds` and `HasPermutationCancellation`, with a smooth compactly supported profile and a chart matching the ranks. The chosen ordered pairs have distinct endpoints.

`HasAlignedStripBounds.integral_eq` assumes that all selected pairs have zero remaining pole order. The residual product is then one. `exists_wall_sum` identifies the original sum with a regular numerator almost everywhere on both walls. The integral equality follows from `IsRegularIntervalStrip.integral_eq`.

For the crossing calculation, suppose every selected pair of nonzero remaining order starts with the same singleton $j$. The linked interval condition `alignedPoleOrder_eq` forces this order to be one and the reference top of $j$ to exceed the other top by one. The second index determines the pair. Hence `alignedPoleProduct_eq_singleton` identifies the remaining product with the product of `singletonLineFactor` over the finite set `alignedCrossings` of those second indices.

`exists_aligned_wall_shift` assumes these indices have the same rank as $j$, that their real centre coordinates are distinct with pairwise distances less than $1/2$, and that the line moves $j$ relative to all other intervals with common positive speed. Each listed pole must have real part strictly between the two walls. For each pair of translation variables the theorem chooses a regular strip numerator whose quotient recovers the original wall sum almost everywhere on each wall. Applying `groupedPlanePairing_shift` and integral congruence at the endpoints gives the upper grouped pairing as the lower pairing plus the sum of the grouped residue pairings. The factor for interval $h$ is
$$
2\pi\sqrt{\frac{m_j m_h}{m_j+m_h}}.
$$
The pairing takes the complex conjugate of the integral. The residue uses `singletonPlaneResidueCoefficient` restricted to the hyperplane orthogonal to the difference normal. This formula does not identify those residues with new permutation sums.
