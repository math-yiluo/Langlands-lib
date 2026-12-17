# Adjacent intertwining values and inversion products

`HasAdjacentValue F B i j cond v p` asks for a function $r$ of one complex variable that gives the value at $p$ of the block swap operator on $v$ as $r(s_i-s_j)$ whenever $\Re(s_i-s_j)$ exceeds a bound. It requires `HasPairClearing r cond`. Thus the initial values, multiplied by $z-1$ if `cond` holds and by $1$ otherwise, extend analytically to a neighborhood of each point of the closed right half-plane, with polynomial growth on each closed vertical strip there.

`DatumGramContour.HasAdjacentClearing` imposes this condition on intermediate vectors. For each permutation $w$ and adjacent $i<j$ with $w^{-1}i<w^{-1}j$, it asks for a threshold for `permutationSpan` above which every vector in that span satisfies `HasAdjacentValue` for the reordered blocks at every adelic point. The condition for allowing a pole is equality of the labels of $w^{-1}i$ and $w^{-1}j$. The one-variable function and its agreement threshold can depend on the vector and point.

These definitions isolate the one-variable hypothesis needed for the following internal reduction. Assume a cuspidal datum section with split-centre-trivial inducing realizations, compact adelic additive quotient, and the adjacent clearing hypothesis.

* `HasAdjacentClearing.step` interpolates the earlier output using `exists_permutationInterpolation`, after imposing both the threshold for clearing and the threshold for automorphy from `exists_permutationSpan_le`. `exists_datumAdjacentCocycle` expresses the next output by applying the adjacent operator. `exists_datumAdjacent_sum_mul` distributes it over the finite interpolation sum. Each new coefficient is then the prescribed function of the new difference. A common larger threshold works since the list is finite and the two original indices are ordered.
* Given a coroot chart, `HasAdjacentClearing.point` proves `HasPointInversionProducts`. The identity permutation gives a constant by `datumPermutationOperator_one`. Induction on the inversion count uses `mem_gapProductSpan_of_adjacent` and the step above. `datumPermutationOperator_eq_pointIntertwiner` identifies the Gram terms.
* `HasAdjacentClearing.initial` applies `HasPointInversionProducts.initial` to obtain the corresponding expansions for the averaged initial coefficients.

The reduction assumes the one-variable continuation estimates. It does not assert them for arbitrary automorphic vectors.
