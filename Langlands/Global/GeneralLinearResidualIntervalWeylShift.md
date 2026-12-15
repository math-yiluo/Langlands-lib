# Singleton shifts with both translation characters

For a height interval chart, `lineParameter` expands the affine line of complex centres into block parameters in the specified slot order. `wallEntry` integrates a scalar kernel against `weylHeightTest` on a vertical wall in Euclidean centre coordinates, and conjugates the result. `poleEntry` does the same on an imaginary crossing plane with the block parameters evaluated at the corresponding pole.

`wallEntry_shift` gives the right wall as the left wall plus the sum of the pole entries weighted by
\[
  2\pi\sqrt{\frac{m_t m_h}{m_t+m_h}}.
\]
Here $t$ is a singleton. The direction has equal positive slopes against the other intervals. The crossed intervals have the singleton's rank, their base centres are distinct and pairwise less than $1/2$ apart, and their poles are strictly inside the strip. The scalar kernel is the quotient of a measurable numerator by the product of the corresponding singleton factors. The numerator must be holomorphic on the strip on almost every slice in the sense of `DifferentiableOn` and satisfy `HasIntervalCentreStripDecay`.

The formula follows from `integral_singletonPlaneShift_of_decay`. For fixed height translations the Weyl test is holomorphic along each line. Its norm depends only on the real block parameters, so it is bounded by compactness of the real segment. Multiplying the numerator by the test therefore preserves the hypotheses of the shift. Dividing the resulting formula by $i$ and conjugating gives the stated identity of functions of both translations. The result concerns a single shift, without identifying the residue kernel with any particular intertwining operator.
