# Finite affine crossing words of real standard blocks

A `BlockWord` consists of adjacent real block crossings joined at their marked endpoint lists. The slope follows its block through each crossing. Each adjacent map is the restriction of a character word as in `RealAffineBlockCrossing`, written on the base carrier of the concatenated list. `forward` composes the restricted maps in the order of the crossings. `backward` uses the opposite maps in reverse order, and `order` adds the scalar reciprocal orders.

`BlockWord.isAffineReciprocal` gives the compact and affine Lie intertwining equations for both composites and the two scalar identities. Composition cancels the inner pair first. The resulting scalar passes through the linear maps, and multiplying the two scalars adds their orders.

`BlockWord.realAffineBlockWord` constructs a word for any permutation when all the slopes are distinct. The induction on list permutations puts the fixed head into the surrounding prefix, uses the adjacent construction for a swap, and composes the words in the transitive case. Permuting the marked entries preserves the distinctness of the slopes and the total rank.

`nonempty_reverse_word` assigns integer slopes beginning at zero and applies the permutation result to the reversed marked list. The two underlying lists are the original blocks and their reversal.
