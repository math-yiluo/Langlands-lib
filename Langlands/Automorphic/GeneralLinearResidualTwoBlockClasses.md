# The two-block cuspidal classes at the possible pole

`blockSwapLineExponent r t z` lists the two centred determinant exponents for block sizes $r+1$ and $t+1$. They are
$$
  z\frac{t+1}{r+t+2},\qquad -z\frac{r+1}{r+t+2}.
$$
Their difference is $z$ and the weighted sum with the block sizes is zero. `smul_lineParameter_eq_blockSwapLineExponent` checks these coefficients in the tensor expression for the actual parameter `z • lineParameter F r t` by distributing scalar multiplication over the sum of determinant characters.

`blockSwapLineClass T T' z` lists the positive-rank cuspidal classes of the corresponding determinant twists of $T$ and `dualRealization T'`, the two inducing realizations. At equal block sizes and $z=1$ the exponents are $1/2$ and $-1/2$, exactly the exponents of `spehBlockCharacter F 2`. The self-pair condition supplies an equivalence of the two inducing realizations. Transport it through the common determinant twist on the second block by `OperatorRealization.Equivalence.heckeDeterminantTwist` and pass to iso-classes. This proves `blockSwapLineClass_one_of_selfPair` for each index.

`blockSwapLineClass_multiset_of_residue` assumes a Gram shift with `IsBlockSwapSelfPair T T'` as its pole condition. If the scalar residue is nonzero, the vanishing clause of the shift forces that condition. Pointwise equality gives the multiset equality, preserving multiplicities. This calculation concerns the classes attached to the line. Relating them to a given finite induced constituent requires a separate spectral argument.
