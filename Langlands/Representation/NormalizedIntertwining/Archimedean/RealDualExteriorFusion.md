# Extending the exterior projection by one entry

Let $d$ give a real unitary discrete series block $\delta$ of rank two,
and let $\delta'$ have parameter `nextData d` with weight increased by one.
Take centered segment quotients $I,I'$ of length $k+1$ and $J,X$ of length
$k+2$ for the respective blocks. Assume `ExteriorStepEntry` for both
$(\delta,\delta')$ and $(I,I')$. Then `realDualExteriorFusion` identifies
the central projection of $X$ tensored with the shifted dual exterior
power of degree $k+2$ with a copy of $J$. The trace shift is $1/2$ and
the character is the centered one for $d$ at length $k+2$.

The proof specializes `realSegmentFusionProjection`. The fine descending
induction maps onto $J$ by the definition of segment quotient, and $J$ is
simple. `realDualExteriorParameters` supplies the character in both fine
orders and ensures that every central element taking value one there acts
nontrivially on the tensor over $X$.

* `topSide` uses `realDualExteriorRefinement` and `centeredSegmentTopFusion`.
  The first map carries the character from the descending fine induction
  to the partial induction. The second maps the latter onto $J$, so it is
  nonzero. For the raised blocks the second map, tensored with the
  exterior power, surjects onto the tensor over $X$.
* `bottomSide` uses `realDualExteriorReverseFusion`. The reflected partial
  induction contains $J$ and embeds in the reversed fine induction, giving
  nonvanishing and the same character. Tensoring the raised embedding
  of $X$ preserves injectivity by flatness over the complex numbers.

In each case `realDualExteriorPartial` gives the projection on the partial
induction. Together the two projections satisfy the quotient and submodule
conditions of the fusion theorem.
