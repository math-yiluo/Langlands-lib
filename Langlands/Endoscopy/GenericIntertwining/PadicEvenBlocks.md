# Standard blocks for a nonsplit even orthogonal diagram

`PadicEvenBlocksStatement` supplies the parameter used in the p-adic determinant calculation for AGIKMS v3, §1.7, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The archimedean case is separate.

Let $L$ be a standard Levi in type D whose diagram action changes the sign of coordinate $l$ alone. Fix a p-adic reciprocity family, an additive character, a Weil element $w$ over $-1$, and a quadratic splitting with character $\eta$. The path begins at the positive restricted weights. Take the standard L-representation blocks $X$, a family of Weil–Deligne pairs satisfying `BlockPairs` with continuous underlying representations, and the contragredient class relation `OppositeBlocks`.

For a torus value $\tau$, `EvenDiagonals` asks for a triangularization of each standard block at $(w^{-1},1)$ indexed by its standard lines. Its entry on $a$ is $\tau(a)$ multiplied by $\eta(w^{-1})$ when $a_l>0$. Among the signed axes only $+e_l$ receives this multiplier. The conclusion gives a `PadicClassical.Parameter` with the prescribed splitting, pairs and torus value.

This criterion comes from the two eigencharacters of the exchange of the last two standard lines. For a positive difference $a-b$ the positive-level axis $a$ has zero $l$-coordinate, so the diagram sign on the difference occurs for $(a-b)_l<0$. This distinguishes exactly one line in each exchanged pair of coroots. `QuadraticRootBasisStatement` recovers the pinned action from these signs.
