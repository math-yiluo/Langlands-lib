# Real Weil blocks and character positions

A position consists of a parity $p$ and an exponent $s$. Its unscaled density at $z$ is `realPair p (z + s)`. `RealPositions` assigns a character its own parity and exponent. For an induced block of exponent $u$ and weight of absolute value $k$, it relates the block to the ordered pair

$$
(p,u+k/2),\quad(q,u-k/2),\qquad k+p+q\equiv 1\pmod 2.
$$

`RealPositionList` concatenates these choices in the given block order. These relations specify the data needed for a scalar identity. They make no assertion about the occurrence of the positions in a particular induced representation.

`RealPositions.density` identifies the product of the position densities with the corresponding real block density on a punctured neighborhood of every complex parameter. The character case is immediate and the induced case is `splitDensity_eq` translated by $u$.

`positionPairs` takes every pair of positions in two lists and adds their parities and their exponents. `RealPositions.tensor` compares the resulting product with the density of `RealBlock.tensor`. A character twist changes both parities of a split induced block by the same amount, preserving the odd sum condition. For two induced blocks, `tensorDensity_eq` at the translated parameter gives the two factors indexed by the sum and absolute difference of the absolute weights. These are the absolute weights of the two terms of the tensor decomposition, possibly interchanged. This argument includes weight zero.

`RealPositionList.density` and `RealPositionList.tensor` multiply these identities by induction on the presentations. For `RealBlocks`, `scaled_density` and `scaled_tensor` incorporate the character scale $a$ by multiplying by $|a|^{-1}$ per position. The number of positions equals the real rank, and taking all pairs multiplies the two lengths. In particular `scaled_tensor` compares with the actual density of `RealBlocks.pair` for every nonzero real character scale, on a punctured neighborhood of each parameter.
