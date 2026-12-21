# Proof of the character formula for paired blocks

`BlockParameters.atKey_character` compares the two representatives supplied by `AtKey` and `Presents`. Equality of their classes gives an invertible intertwiner, so their matrix traces agree. Evaluating the presentation at the norm diagonal and applying `Compatible` term by term expresses the character at the key as the sum of the characters of its pieces. Surjectivity of the chosen Weil isomorphism gives this formula on the whole common group.

For the conjugate dual, transposition preserves trace and inversion in the representation comes from inversion of the argument. The norm diagonal is a homomorphism and is invariant under the quadratic action. Thus each dual block at the norm diagonal contributes the character of its original piece at the same transformed argument.

`blockParameter` expands the decomposition of the larger multiset, uses `StandardParameter.Realizes.character_eq` at both arguments to identify the two sums over the removed half, and cancels the character sum for the smaller key.
