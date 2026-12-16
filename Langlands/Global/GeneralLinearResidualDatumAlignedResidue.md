# Singleton residues of the original grouped sum

In the interval contour shift of Mœglin and Waldspurger (1989, §III.6), a singleton can attach to the top of another interval. This module derives a formula for the corresponding grouped integral from `HasAlignedStripBounds.exists_regular_limit` and `groupedPlanePairing_shift`.

For a moving singleton $j$ and an interval $h$, let $L_h(s)$ denote `singletonGap`, the top entry of $j$ minus the top entry of $h$ minus one. Suppose every selected pair of positive remaining order starts at $j$. The linked interval criterion `alignedPoleOrder_eq` forces order one and a reference top difference of one for each such pair. The second index determines the pair, so `alignedPoleProduct_eq_gaps` gives the product of $L_h$ over the crossing set $S$ at every spectral parameter. On a contour line these gaps are exactly `singletonLineFactor`.

Write $v$ for `blockDirection`. At a point $s$ of the crossing plane for $h$, `transverseResidue` uses the punctured limit
$$
\lim_{z\to 0,\ z\ne 0} L_h(s+zv) T(s+zv).
$$
The definition uses `limUnder`. Its use in the shift theorem is justified by actual convergence. Assume a common positive speed of $j$ relative to all other intervals and distinct real centres on $S$ with pairwise distances less than $1/2$. Then `singletonLinePole_injOn_of_close` separates the roots at every transverse point. All the gaps indexed by $S\setminus\{h\}$ have nonzero product at the crossing. `tendsto_singletonGap_mul` divides the limit with all factors present by this continuous product, which stays nonzero near the crossing. Thus `transverseResidue_eq` identifies the limit with `singletonPlaneResidueCoefficient` whenever the full numerator has the stated strip limits and the pole lies strictly inside the strip. `crossingParameter` computes $s$ using the transverse projection and the line pole.

`DatumGramContour.aligned_wall_shift` takes $T$ to be the sum of the permutation terms for each pair of translation variables. It assumes `HasAlignedStripBounds`, `HasPermutationCancellation` on an open set, a smooth compactly supported profile, matching chart ranks, distinct endpoints of each selected pair, the preceding crossing geometry, equal ranks of the two intervals at every crossing, and all indicated poles strictly between the walls. Using almost-everywhere recovery of the wall sums and the residue identification gives the upper grouped pairing as the lower pairing plus the grouped plane pairings of these limits, with coefficients
$$
2\pi\sqrt{\frac{m_jm_h}{m_j+m_h}}.
$$
The pairing includes complex conjugation. This argument requires convergence for the grouped expression only. It leaves the computation of the limits for specific intertwining operators separate.
