# Refining normalized operators on scalar function models

`RefinementCarrierEqualities` records equality of the source and target K-finite function spaces at every pair of coarse and refined parameters. The refined shifts cancel when taking differences from the base parameter, leaving the coarse diagonal exponents. The same holds after permutation, because the coarse and refined permutations act alike on matrix coordinates.

A fine unnormalized presentation then gives a coarse unnormalized presentation. A sufficiently far coarse convergence chamber maps inside the fine chamber. On that chamber both presentations use the same signed Weyl representative and the same product integral on the common matrix inversion roots. The denominator of the coarse presentation is the restriction of the fine denominator.

`IsNormalizedValue.of_equal_carrier_refinement` additionally assumes that the two cleared normalizing factors identify under the restriction, with compatible Langlands parameters. It pulls back both the normalized and unnormalized presentations. The cleared normalization identity is preserved by the carrier equivalences, and regularity of the fine normalized denominator at the refined parameter gives regularity at the coarse parameter. The resulting value is the fine value transported by the identity on the scalar functions.
