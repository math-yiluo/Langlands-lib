# Geometric matching for the CM Frobenius field

The rational and away entries of a Kottwitz triple must be conjugate over an algebraic closure at each retained prime. `traitCMGlobalEmbedding` uses the away embeddings of the fixed tuple together with the unramified and signature charts to construct the rational embedding. `traitCMGlobalEmbedding_matching` proves the required conjugacies for the resulting point and the framed Frobenius whenever the away test with regular support has nonzero value there and the division hypothesis holds.

The proof uses two algebraic facts.

* `isConj_of_underlying_conj` uses an imaginary quadratic subfield of the center. Choosing an embedding in the algebraically closed coefficient field splits the similitude group into one group of algebra units and the scalar units. Projecting an algebra conjugator to the first factor and taking the identity in the second gives a group conjugator whenever the multipliers agree.
* `CMGlobalEmbedding.matching` tensors the global embedding with the coefficient field. It remains injective by flatness. This embedding and the given local one respect the center and have maximal degree, so `maximalSubfieldConjugacy` conjugates them by an algebra unit. Evaluating at the Weil generator and changing coefficients to an algebraically closed field gives the underlying conjugacy. The preceding fact then applies.

For the fixed tuple, the local map is `traitFrobeniusCenterMap` with the original rational algebra structure of the operator field. The generator acts as the local framed Frobenius. The multiplier identity follows by projecting `traitFramedFrobenius_multiplier` to the chosen prime. No rational conjugacy in the local similitude group is asserted.
