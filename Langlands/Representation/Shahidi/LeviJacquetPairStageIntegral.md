# The pair integral in the factor maps of an adjacent swap

`firstPairStagesLiteralMap` and `lastPairStagesLiteralMap` read the pair components of the adjacent operators in \((AB)C\) and \(A(BC)\) as intertwiners of the corresponding two-block classification families. In each pair slot the refinement gives the two-block shape, the label transposition, and the two exponents. The equality `pairSmoothFamily_eq_twoBlockFactors` then identifies the two inducing families. The map is cast along the resulting equality of induction data, which changes both the source and the permuted target.

The two `isIntertwiningIntegral` lemmas use substitution of that data equality to identify the weak integral predicates for the same measure. Substitution also identifies the values of the cast map and the stage map on heterogeneously equal sections.

The two `InducingMaps_pair_apply` lemmas identify these same values in the factor realizations used for the Jacquet integrals. The source equivalence cancels its inverse in `inducingMapsUnderFactorEquiv`. On the target, `exchangedVector_heq` relates the permuted section to the section of the exchanged pair. The rank transport of the target factors and the corresponding source-factor comparison for the reordered triple then identify the image with `twistedPairTargetSection`.
