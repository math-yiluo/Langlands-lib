# Tempered rows for the diagonal restriction

`RowContext` packages the common choices of extension data, involution, additive character and full correspondence for a comparison of Arthur rows. Its `TemperedComparison` hypothesis asks for the terminal sign on a family of tempered parameters of common parity and positive individual ranks, against the prescribed row for the swapped parameters. `ordinary` forgets the sign by using that the scalar is a power of $-1$ and hence nonzero.

For the mixed case of AGIKMS, Corollary 4.5.3 and §7.6, replace the chosen occurrence by its diagonal restriction to the Deligne factor. The parity form still works because invariance can be tested on the diagonal element. The infinitesimal multiset is definitionally unchanged at each position, so `signDiagonal` proves equality of the two signs even when parameters occur repeatedly. Swapping the resulting family updates precisely the selected position to the diagonal restriction on the Arthur factor.

Given `ArthurRowStatement` and `TemperedComparison`, `diagonal` chooses a row for this tempered family and compares it with the prescribed updated row using the original family sign. `isolated` makes the ordinary comparison for the selected factor alone. These are reductions to tempered comparisons and row existence.
