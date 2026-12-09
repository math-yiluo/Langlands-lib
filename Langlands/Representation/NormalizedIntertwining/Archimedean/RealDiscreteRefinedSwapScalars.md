# Normalizing scalars for opposite real refined permutations

This module compares the normalizing ratios in Mœglin–Waldspurger, §I.1, with the ratios obtained by replacing each real discrete-series block by its ordered characters in the principal-series quotient realization.

`normalizationRatio_refinement_opposite` pairs each inversion of a block permutation with the reversed inversion of its inverse. Each refined inversion lies over a coarse inversion. The two opposite scalars over that coarse inversion factor as a product over all crossings of its two character lists by `RealSwapRefinement.swapScalar_refine`. Multiplying these identities gives the comparison. The hypotheses require positive weight for each induced block and nonzero imaginary parts for the inverted effective differences.

`difference_refinement_im` shows that repeating the coarse spectral parameters preserves the imaginary part of each crossing difference. The characters of a discrete-series block differ in their exponents by real shifts. At nonreal effective differences all reciprocal Gamma factors in both cleared normalizing factors are nonzero, since every tensor constituent has the same imaginary exponent difference.
