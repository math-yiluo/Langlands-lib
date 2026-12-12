# Real discrete-series inversion holomorphy with the weighted strip

`realDiscreteWeightedInversion` gives point holomorphy of a normalized permutation intertwiner when every inverted pair \((i,j)\) satisfies
\[
\operatorname{Re}(s_i-s_j)>-1-|t_i-t_j|.
\]
Here \(t_i,t_j\) are the parameters of the individual real discrete series in Mœglin–Waldspurger I.3. The pairwise width comes from `realDiscreteWeightedStripIrreducibility`.

For two blocks with a negative inversion difference, the reverse swap has a positive difference and is regular and nonzero. Its source is irreducible by the weighted strip theorem. The injective reverse value gives regularity of the forward swap by `realDiscreteAdjacentHolomorphicAt_of_opposite_injective`. Nonnegative differences use the real adjacent holomorphy theorem. The proof lifts the two-block result along the standard models of the exchanged pair, then uses a length-additive decomposition and the normalized cocycle for the complete permutation.
