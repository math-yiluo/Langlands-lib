# Passing from a tensor block basis to the products

`initialTensor_of_blocks` derives the product formulas from `TensorBlocksStatement` and `BlockGammaStatement`. Index the tensor blocks by the pairs of a GL weight and a block of the second parameter. The Deligne action on each tensor of the two bases is trivial by multiplicativity of `tensorGL`. Apply the monodromy product formula in the resulting block basis. Transport the finite product along the equivalence indexing the pairs and interchange its two indices. Reversing the GL weights gives the order in `initialBlock`, and the multiset enumeration supplies all multiplicities.

For the second formula, induct on the original multiset. In the contribution of one string, exchange its weights with the GL weights and then with the multiset of spectral values. Reflecting the length-$d$ range gives the twists $2j+1-d$ in `initialString`. The empty multiset contributes one.

`initialTensor` instantiates both block results with `tensorBlocks` and `blockGamma`.
