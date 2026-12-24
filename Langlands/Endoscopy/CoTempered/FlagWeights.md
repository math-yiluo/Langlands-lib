# Defining cocharacters and the order of the flag blocks

The integer ranks used for the six changes of flags in the proof of AGIKMS, Theorem 6.5.1, encode orders. The split component cocharacter of a root presentation comes from an existence theorem. Its pairings with matrix weights need not equal particular integer ranks. This module proves that a displayed cocharacter for the same parabolic suffices to verify the order tests in [`OrderedDiagonalBlocks`](OrderedDiagonalBlocks.md).

## Sign on a relative root

Suppose two cocharacters of the same split component define the same parabolic as subgroup functors. For an ambient relative root $\alpha$, the two pairings are nonnegative simultaneously. Indeed, `RelativeRoot.subgroupRelativeRoots_dynamicParabolic` identifies the nonnegativity test with membership in the root support of the common parabolic. Taking complements gives the strict negative test. The composite embedding of the split component in the ambient group is a closed split subtorus. For a connected reductive ambient group, $-\alpha$ is also a relative root. Applying the strict negative test to it gives the strict positive test for $\alpha$.

## Passage to matrix coordinates

`FlagOrder` records a displayed cocharacter realizing the parabolic and the implication from strictly decreasing cocharacter weights to strictly increasing order labels. For example `ofAffine` permits weights $u-ds_i$ with integral $d>0$, and `chosen` specializes to the chosen cocharacter with weights $-s_i$.

`OrderedDiagonalBlocks.ofOrders` takes one such realization for each flag, along with the diagonalization, character pairings and dual form identity. If the difference of the matrix weights at $i,j$ is a relative root with positive source pairing and negative target pairing, the sign comparisons transfer both tests to the displayed cocharacters. Their orders give $s_i<s_j$ and $t_j<t_i$. This is the crossing needed by `OrderedDiagonalBlocks.strict` for the convergence direction. The comparison makes no assertion about signs on differences that are not relative roots.
