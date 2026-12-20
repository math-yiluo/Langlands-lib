# Proof of the character change for standard data

`Langlands.Endoscopy.CoTempered.standardParameter` proves `StandardParameterStatement`. The argument is linear algebra and addition of characters on multisets.

The character formula [`Realizes.character_eq`](StandardBlockSum.md) uses conjugation by the matrix of the direct sum presentation. Reindexing does not change the trace, and the trace of the block diagonal is the sum of the traces of its blocks.

`StandardParameter.difference` allows the rearranged sum to be given directly by its character. This intermediate formula makes the calculation independent of the choice of matrices for opposite segments. The theorem applies it with the character furnished by the fourth realization.

To compute the character of a reflected piece, invert the argument after applying the specified conjugation to the Weil coordinate. Transposition preserves the trace. Applying this change of argument twice acts trivially in the ordinary case. In the quadratic case it conjugates by the square of the lift, an element of the Weil subgroup, so the character is again unchanged.

The proof then uses induction on the added multiset. An entry of exponent zero contributes its pair to the tempered part. A positive exponent contributes the pair to the other summands. A negative exponent contributes the same two traces in the reverse order by double reflection. Applying the direct sum formula to all four realizations cancels the original tempered term and the paired multiset common to the two full parameters. What remains is the character of the added GL representation and its reflection.
