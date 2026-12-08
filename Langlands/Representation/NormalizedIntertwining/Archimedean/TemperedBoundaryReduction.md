# Tempered nonvanishing by length-additive composition

`TemperedBoundaryReductionFor` states that the tempered closed-cone theorem follows from closed-cone holomorphy, length-additive composition of regular values, strict-cone nonvanishing, and injectivity at points with zero real part on every inverted difference. The theorem `temperedHolomorphyFor_of_lengthAdditive_of_strict_and_equal` proves this implication.

The proof uses the longest-permutation reduction for the nonvanishing assertion of Mœglin–Waldspurger (1989), §I.1 (2). It verifies additivity of length for each composition. An inclusion of the first factor's inversions in the inversions of the product ensures that the second factor reverses none of them back. The two sets of inverted pairs then form a disjoint union after inverse transport of the second factor's pairs.

To reduce to reversal, the proof first sorts the real parts in decreasing order, preserving index order at ties. The permutation from this order to the original order inverts only strict pairs. The closed-cone inequalities for the specified permutation prevent cancellation of those inversions, so the two permutations compose with additive length. Completing their product to reversal also has additive length. A zero value for the specified permutation would thus give a zero value for reversal.

For reversal of a tuple with decreasing real parts, the stable sort in increasing order crosses only strict pairs. The permutation that finishes reversal crosses pairs with equal real parts. This composition has additive length, and injectivity of its second map preserves the nonzero value of its first map.
