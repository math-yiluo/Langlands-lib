# The two cosets of the mixed Artin factor

`unitaryMixedDiagonal` proves `UnitaryMixedDiagonalStatement`, the mixed block calculation for the classical cocycle in the p-adic determinant computation of AGIKMS v3, Appendix A.6, Lemma A.6.1. The archimedean computation is separate.

Apply `classicalBlockDiagonals` to triangularizations of the two standard weight spaces at a given subgroup element. Composing the indexing bijections labels the mixed parameter by pairs of positions, with entries the first values divided by the second.

To pass to the Artin pair at a subgroup element $z$, use `factorCoords_weil` at the inverse argument with trivial norm diagonal. Dual coordinates in the triangular basis give a triangular action with the negative of the original index as height. Indeed, evaluation on a basis vector gives a sum over its column in the upper triangular matrix. Entries below the diagonal vanish, and the terms above it vanish by the higher-coordinate condition. The norm diagonal at $w^{-1}$ is trivial by `padicArtinWeights`. Its restriction to the subgroup is the norm diagonal there, so conjugation and squaring preserve the needed triviality.

Use `unitaryInductionDiagonal` on the restriction to the nested subgroup. For $w$ inside that subgroup, write $t_i=t(e_i)$ and use the standard diagonals at $w^{-1}$ and $sw^{-1}s^{-1}$. The resulting values $t_i/t_j$ and $t_{j^*}/t_{i^*}$ match the two rectangles. Here the quadratic character is one. For $w$ outside, the diagonal at the inverse square is $(t_i/t_j)^2$ by anti-invariance. Induction supplies the two signs of $t_i/t_j$. The torus value agrees on the two exchanged lines and $\eta(w)=-1$ by `outside_sign`, so marking the second rectangle gives the required signs.

Finally transport the coordinates along the given pair equivalence and sort them using the bijection to the absolute root lines. The exchange of the rectangles verifies the diagram condition.
