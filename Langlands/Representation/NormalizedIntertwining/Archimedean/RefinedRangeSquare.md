# Range transport under pointwise refinement

`refinedRangeSquare_of_data_eq` uses the square in
`RefinedIntertwiningAtPointFor`. The surjective source map means that the
compact identification on the target carries the coarse image onto the
refined image. Equal presentations of the refined inducing data give the
same assertion by transport along the equalities of the shapes, blocks,
parameters and permutations. `RefinementRangeSquare` records the resulting
range identification together with regularity of the coarse arrow.

For two arrows with common coarse target, `exists_apply_eq_of_refined_range_le`
uses the compact admissibility of that target. The two refinement squares can
use different bijective identifications. Together with the other inclusion
of the coarse images, the abstract compact range comparison recovers the
desired inclusion as the existence of a preimage with the same value as a
function on the group. This applies to the induction-in-stages identifications
in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.11, p. 641.
