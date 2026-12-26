# Power traces of the binary packet

`Langlands.Endoscopy.Classification.binaryTransfer` proves [`BinaryTransferStatement`](BinaryTransfer.md).

`binaryTransfer` applies `PacketTable.sArthur_eq_zero` at the presented tempered parameter. The value in ECR1 therefore has trivial pairing weights. Multiplying the principal relation by the component index and applying `distribution_shift` gives the sum of the packet characters on the translated indicator. The assumed twisted comparison identifies that sum with the trace of the standard Weil representation.

## A trace on a finite-dimensional space

For a label $j$ with model $V_j$, the $K$-fixed space is finite dimensional by admissibility. Since the torus is abelian and contains $K$, it acts on $V_j^K$. The integrated action of the translated indicator is the fixed projection followed by this torus operator and inclusion. Cycling the finite-rank trace through the projection and using that the projection fixes $V_j^K$ gives the ordinary trace of the operator on $V_j^K$. This is `BinaryTrace.torus_trace`.

## Recovering the weights

`BinaryTrace.trace_sum_spectrum` compares a finite family of representations with one representation of the same group, assuming equality of the sum of traces and the single trace on every element. Apply it to the torus operators pulled back by reciprocity and the chosen coordinate, with the standard Weil operators on the other side. At powers of any one element the equality gives equality of all power sums of the characteristic roots. For the family the multiset is the concatenation over all occurrences. Group elements act invertibly, so zero cannot occur on either side. The power-sum uniqueness theorem for multisets in characteristic zero gives equality with multiplicities. In particular every eigenvalue in each summand occurs on the other side.

To handle one occurrence, start with a nonzero smooth vector and choose a level for the comparison inside its open fixing subgroup. The fixed space is then nonzero. The commuting torus operators there have a common eigenvector, whose eigenvalues give a character. Viewing this vector in the original model gives the required line. The same level works for all Weil elements, so the trace argument applies everywhere to this one character. Repeating the argument for every occurrence proves `BinaryLines`. The last part of `binaryCharacters` yields `TemperedTests`.
