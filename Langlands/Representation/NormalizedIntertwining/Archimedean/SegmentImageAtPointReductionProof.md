# Proof of the reduction for the archimedean segment image inclusion

`segmentImageAtPointReduction` proves `SegmentImageAtPointReductionStatement` for
both `ℝ` and `ℂ`. Choose a discrete-series presentation of each inducing block and
repeat it in every copy of its segment. The two coarse permutations lift to
permutations of the flattened blocks. The bounds on the shifts give the refined
source gap and the bound on the refined segment centres.

`segmentImageAtPointFor_of_cocycle_inputs` uses the discrete-series cocycle on the
refined side and the length-additive cocycle on the coarse side.
`refinedImageAtPoint_of_discreteSeriesCocycle` obtains the inclusion between the two refined images by
factoring the operators through grouped order, applying the discrete-series
point inclusion in that order, and composing with the same return arrow. It also
gives regularity for the three refined arrows that compare with the three coarse
arrows. The comparison with the second coarse arrow uses the compatibility of
refinement with successive permutations. The normalized cocycle with the
identity and cancellation of denominators show that the supplied restricted
values of the coarse operators are values of the full operators at the point.

`segmentReversal_mul_length_of_parameter_gap` shows that the coarse product is
length-additive by condition (a) and `ε ≤ 1`. The coarse composition gives the
opposite inclusion. The refinement squares allow
different compact identifications of the common target. Their compatibility
with the two inclusions gives an injective compact endomorphism of the image of
the reversal whose values lie in the image of the full operator. Induction of
admissible blocks is compact-admissible, so the endomorphism is surjective by
the finite-multiplicity argument of `subrepresentation_le_of_map_le`. The
resulting inclusion is exactly the required equality of vectors as functions on
`GL_N(F)`.

The argument uses the discrete-series regrouping in Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, §I.11 (ii), printed pp. 641–643, with the point
assertion of §I.8, printed pp. 634–638.
