# Detecting obstructions by ordered triples

For slot ranks \(d\) and labels \(L\) such that equal labels imply equal ranks, `noObstruction_iff` gives two necessary and sufficient conditions for every inverted equal-label pair of every rank-preserving permutation to pass `AllowsPairShift`.

* At most one ordered pair \(i<j\) has equal labels.
* There are no triples \(i<j<k\) and \(x<y<z\) with \((d_i,d_j,d_k)=(d_z,d_y,d_x)\) and either \(L_i=L_j\) or \(L_j=L_k\).

The second pattern is `HasReversedTriple`. Slots consecutive in a triple can be separated by other slots in the original order. The two triples may overlap.

The equivalence is a combinatorial consequence of the two clauses in `AllowsPairShift`. Reversing each rank fibre by its finite order isomorphism inverts all the equal-label pairs simultaneously. Applying the second clause in both directions forces any two pairs to have the same first slot and then the same second slot. For the triple test, successive transpositions of destination slots extend the three prescribed images to a rank-preserving permutation. One inversion then ends where the next begins, violating the first clause at the equal-label pair. Conversely, a violation of the first clause gives a reversed triple by reading off the three images. Uniqueness of the equal-label pair ensures the second clause.

`noObstruction_of_card_ranks_le_one` shows that at most one ordered pair of equal ranks suffices. In a reversed triple the equal-label pair and its reversed image would have to be the same ordered pair of ranks, forcing a further repeated rank between the other two slots. Applied to `sourceLabels`, the rank projection gives the required implication from label equality. Thus `DatumGramContour.expansion_of_card_ranks_le_one` follows from `expansion_of_noObstruction` for every smooth compactly supported profile and datum section with more than one block and trivial split-centre actions.
