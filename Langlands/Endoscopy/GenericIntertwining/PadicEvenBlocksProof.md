# Signed diagonals on the returning even orthogonal coroot fibres

`padicEvenBlocks` proves `PadicEvenBlocksStatement`, a p-adic parameter criterion for AGIKMS v3, Appendix A.6, Lemma A.6.1. The archimedean case is separate.

The diagram preserves each coroot fibre. Indeed, it preserves positivity by standardness and preserves restriction by invariance of the dot product on fixed central cocharacters. Its square is the identity. A line is moved precisely when its coefficient at the flipped coordinate $l$ is nonzero, so marking the negative coefficient gives `DiagramSigns`. Fixed lines are unmarked in type D.

Every returning weight starts positive. Apply `classicalCorootLabels` to write it as $\chi-\chi'$ with $\chi$ the restriction of a positive-level axis. Evaluating on the level cocharacter shows that every standard line over $\chi$ has zero $l$-coordinate, since the level itself is fixed and vanishes there. Thus its triangular diagonal is unsigned.

* For $\chi'=-\chi$ each coroot in the fibre is a sum of two such lines. Its $l$-coordinate vanishes, so `padicBlockWeights` gives the required square diagonal directly.
* Otherwise the unique differences $a-b$ enumerate the fibre. Apply `classicalBlockDiagonals` to the mixed block and then `padicSignedArtin` to the corresponding pair. Dividing by the second diagonal replaces its multiplier at $w^{-1}$ by the multiplier at $w$. It occurs for $b_l>0$, exactly when $(a-b)_l<0$.

`padicBlockDuality` uses the opposite standard blocks to identify the dual pairs. `quadraticRootBasis` on each returning fibre now supplies the continuous pinned representation and Levi part. Elsewhere the continuous underlying representations of the given pairs suffice. These choices give the claimed parameter.
