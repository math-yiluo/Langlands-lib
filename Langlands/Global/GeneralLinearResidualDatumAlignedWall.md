# Recovering the permutation sum almost everywhere on each wall

`HeightIntervalChart.wallPermutationSum` evaluates the original finite sum at the plane parameter for a real centre displaced by $a$ along the direction of a line. It uses the full Euclidean imaginary centre variable.

`ae_separated_centres` shows that the imaginary interval centres are pairwise distinct almost everywhere. For two distinct intervals with positive central weights $w_i=m_i d_i$ and $w_j=m_j d_j$, the vector with entries $w_j$ and $-w_i$ in those two positions lies in the central kernel and separates the entries. Thus equality of the two coordinates cuts out a proper linear subspace in Euclidean coordinates. `Measure.addHaar_submodule` gives it measure zero, and there are finitely many pairs.

It follows by taking imaginary parts that both the raw product `alignedDenominator` and the residual `alignedPoleProduct` are nonzero almost everywhere on each plane for pairs of distinct intervals. This holds for every real centre, even when the real parts of a pair coincide.

Under the hypotheses of `HasAlignedStripBounds.exists_regular`, the theorem `HasAlignedStripBounds.exists_wall_sum` supplies a regular strip numerator $g$. At every real coordinate in the strip, its quotient by the residual product agrees almost everywhere with `wallPermutationSum`. The proof uses the centre of each auxiliary disc for membership in the open domain, applies the value formula for the extension on the fixed points of `restrictBlocks`, and changes coordinates via `lineParameter_eq_planeParameter`. The conclusion gives a separate almost everywhere equality on each wall. Integrability at an actual pole does not follow from this equality.
