# Proof of fixedness of the splitting product

`splittingAction` proves [SplittingActionStatement](SplittingAction.md). First use `Splitting.basePoints_map` to move the twist past evaluation of a cocharacter. Reindexing by the permutation of the roots now preserves the product over any stable set, by the transformation law on coroots and invariance of the coefficients.

If a permutation commutes with the twist, so does its inverse. Preservation of positivity therefore gives stability of its inversion set. For the Galois product, the character action commutes with pullback by the inverse twist, since this map is defined over the ground field. Cancel that pullback to see that the permutation bijects the two sets of indices testing negativity. This proves stability of the Galois predicate. The evaluation identity `Splitting.eval_eq` identifies the resulting product with `splittingTorusPart`.
