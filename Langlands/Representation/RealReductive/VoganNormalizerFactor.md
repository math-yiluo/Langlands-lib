# Restricting a fine compact type to the normalizer

The theorem `IsFineCompactType.normalizer_irreducible` gives irreducibility on the compact Weyl normalizer of the minimal pair. It uses the differential stability result for fine types in `VoganSplitNormalizer`. The other ingredients concern any minimal pair and any compact type.

## Finding a representative

`exists_mem_compactWeylNormalizer` adapts the trace maximum argument of `PositiveCartanChamber` to a nonempty compact subset stable under left multiplication by compact one-parameter subgroups. Maximize the trace pairing of the adjoint translate of the regular split element with itself. Differentiating along their bracket gives zero, so positivity forces the bracket to vanish. Conjugating back shows that the inverse translate of the regular element commutes with it. By regularity and minimality this inverse translate belongs to the split part. It commutes with every split element. Conjugating forward and applying the same centralizer criterion puts the forward translates of all split elements in the split part. Thus the maximizer belongs to the normalizer.

## From the differential to the group

`preservers` consists of the elements carrying a given complex subspace into itself. It is closed because the matrix coefficients tested on the subspace and its annihilator are continuous. Stability under a real compact differential implies stability under its one-parameter group. To see this, decompose the restriction of the differential into generalized eigenspaces. On a generalized eigenvector scale the matrix coefficient by the inverse exponential of the eigenvalue. Its derivative is the scaled matrix coefficient for the vector one step down the chain. Induction makes this derivative vanish for functionals annihilating the subspace, and the value at zero also vanishes.

For any compact element, the right translate of `preservers` by its inverse now satisfies the maximum argument. The resulting normalizer element and its inverse preserve the subspace by hypothesis. This shows that the original compact element preserves the subspace as well. Finally `group_irreducible` gives the dichotomy between the zero and the whole subspace. The argument requires no topological connectedness of the compact group.
