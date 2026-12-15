# Holomorphy for two Speh blocks under domination

`Langlands.NormalizedIntertwining.spehPairDominationHolomorphy` proves
`SpehPairDominationHolomorphyStatement` from `SpehPairHolomorphy`. This is the
p-adic case of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.3,
Lemma (i), p. 622.

Write `[a,b]` and `[a',b']` for the real exponent intervals of the two blocks
and `t,t'` for the half-lengths of the underlying discrete series segments.
The proof applies [`spehPairDominationHolomorphy_of`](SpehPairDominationReduction.md)
with six theorems.

For `b' − |t − t'| ≤ b`, the reduction uses `spehBlockRightSplit` to peel off
the lowest exponent of the second block until that block has length one.
`discretePairPoles` rules out poles at the shifted discrete series parameters
in the rank-one case, so `spehPairRankOneHolomorphy` gives holomorphy for the
blocks. In the remaining case the point `b' − |t − t'|` belongs to the first
block's exponent sequence. If it is the last exponent, `spehDiscretePairHolomorphy`
applies directly. Otherwise `spehBlockLeftSplit` cuts the block just after
that point. The lower piece satisfies `spehDiscretePairHolomorphy` and the
upper piece falls under the rank-one case.

For `a' − |t − t'| ≤ a`, swapping the blocks and negating and conjugating
the swapped parameters gives upper endpoints `−a'` and `−a`. The first
inequality now holds for this pair. `spehPairAdjointHolomorphy` transfers
the resulting holomorphy back to the original parameters.
