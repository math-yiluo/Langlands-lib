# Block determinant coordinates of Weyl parameters in the standard family

`datumBlockParameter` pulls the determinant parameter of a block parabolic back to the standard family along `parabolicIso`. It is the sum of the standard-family block characters with the indicated complex coefficients.

For a permutation $\sigma$ the target has sizes $B_{\sigma(i)}$. `weylParameter_datumBlockParameter_permute` shows that any representative of the block permutation class, with compatible Levi conjugation and retraction, carries the parameter with coefficients $s$ to the one with coefficients $s\circ\sigma$.

The proof transports the matrix Levi conjugation and limit retraction along the standard-family isomorphisms. The chamber embedding of the real part after transport depends only on the Weyl class by `chamberEmbedding_weylParameter`. Thus `weylParameter_eq_of_chamberEmbedding_eq` identifies the given Weyl map with the transported map. Compatibility of the maps on the two parabolics allows `weylParameter_parameterRestrict_eq` to reduce the calculation to `blockPermutationWeylParameter_determinantParameter`.

For a class matching the parabolic with itself, `exists_permutation_weylParameter_datumBlockParameter` uses `exists_datumBlockNormalizer` to choose a permutation preserving the block sizes. The permuted shape then equals the source shape. This one permutation works for all compatible Levi maps and all complex coefficient vectors.
