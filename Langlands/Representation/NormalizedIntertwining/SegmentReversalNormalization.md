# Normalization of the simultaneous segment reversal

The simultaneous reversal in Mœglin and Waldspurger, *Le spectre résiduel de
GL(n)*, Annales scientifiques de l'École normale supérieure 22 (1989),
§§I.8 and I.11, applies a longest intertwining operator inside each segment.
The comparison uses the unnormalized integral in stages and the product
formula for the normalizing ratios.

`segmentReversalMapInStages_smul` proves that scaling the local maps scales the
induced map by the product of the scalars. Evaluation of the induced map
reduces the identity to the tensor product of the block maps. On pure tensors,
the scalar identity follows from multilinearity, and tensor extensionality
extends it to all vectors.

`RationalFamily.value_eq_smul_of_normalizing_relation` divides a cleared
normalization identity at a point where the presentation denominators and
the normalizing numerator are nonzero. In `segmentReversal_normalized_inStages`,
the global ratio is the product of the local ratios by
`normalizingFactors_segmentReversal`. Applying this product to the integral
formula `segmentReversal_integral_inStages` gives the comparison of the
operators scaled by their normalizing ratios.
