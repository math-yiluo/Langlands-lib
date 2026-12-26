# Recovering the two endpoints of a restricted unitary coroot

Start with a positive type A coroot $e_i-e_j$ with nonzero restriction. Monotonicity and the criterion for equality of weights give strictly increasing cut labels at the two positions. Either the first label is negative or the reversed second label is negative. Applying descent in the latter case gives the same restriction. The partition into intervals now locates the first position on an initial general linear block.

Write the resulting weights as $\chi,\chi'$. Test any other expression $\nu-\nu'=\chi-\chi'$ on the signed block cocharacter of $\chi$, which belongs to the split centre by `CentralBlocks.block_mem`. The value of a standard coordinate is one at weight $\chi$, minus one at $-\chi$, and zero elsewhere. The right side is positive since $\chi$ is nonzero and $\chi'\ne\chi$. Thus $\nu=\chi$ or $\nu'=-\chi$. Cancellation gives exactly the original pair or $(-\chi',-\chi)$.

For different pairs the two rectangles are disjoint. Each maps injectively to positive coroots by uniqueness of the ordered positions, and the test proves surjectivity. For equal pairs reversal identifies the second position set with the first, and the same argument gives a bijection from one square. Finally the formula for descent takes $e_i-e_j$ to $e_{j^*}-e_{i^*}$, giving the two asserted actions on the labels.
