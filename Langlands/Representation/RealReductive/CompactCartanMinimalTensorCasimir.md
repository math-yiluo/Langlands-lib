# Tensor Casimir at a minimal compact weight

`HasCompactHeightBound` compares compact highest weights by the imaginary part of their values at a fixed Cartan element. A lower bound in this order suffices for the tensor Casimir calculation, with no restriction on the multiplicity at the minimum.

The proof extends the calculations of `CompactCartanBottomTensorCoordinate`, `NoncompactTensorCasimir` and `CompactCartanBottomTensorCasimir`. For a tensor highest weight equal to the sum of the proposed minimum and the second factor's bottom weight, the coefficient at the second factor's bottom line is injective. Indeed, the least height among the nonzero coordinates has to equal the bottom height by the assumed bound. The coordinate map also records how operators preserving the weight spaces of the second factor act on this coefficient.

The Cartan involution on the second factor therefore acts by the same nonzero scalar on the entire tensor highest weight space. The full Casimir preserves this space. Thus both the vector and its Casimir image have the same parity, which forces the mixed noncompact term to vanish by anticommutation. Applying the injective coordinate to the remaining terms gives `lift_traceCasimir_apply_of_minimalTensor`. Its scalar is the compact Casimir at the tensor weight plus the two noncompact contributions.
