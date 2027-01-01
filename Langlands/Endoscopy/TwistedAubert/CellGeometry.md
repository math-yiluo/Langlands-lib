# Signed reversal and the open orbit

Write $B$ for a block shape, $P$ for its standard parabolic and $U^-$
for the opposite unipotent subgroup. Let $w$ be `BlockModels.long`, the
signed representative of block reversal. These calculations connect the
open orbit defined with a permutation matrix to translations by the
representative used in pinned Jacquet transport.

For symmetric $B$, `open_product` proves that if $Pgw^{-1}$ belongs to the
orbit of the reversal matrix under right translation by $P$, then
$g\in P U^-$. The open-cell chart
`Unnormalized.cosetOrbit_reverse_eq_rightTranslate` writes this coset as
$Puw^{-1}$ for $u\in U^-$. Here the inverse reversal permutation agrees
with the reversal permutation because the reversed shape equals $B$.
Cancelling the right translate gives $gu^{-1}\in P$.

`long_lower` uses the radical conjugation formula `mem_reverse`, and
`long_levi` uses `weylRepresentative_conj_leviEmbedding`. They give
$w U^- w^{-1}=U_{B^{\rm rev}}$ and carry the block diagonal of $m$ to
that of the reversed tuple. For a symmetric shape, `fixed_long` specializes
`JacquetTransport.twist_long` to obtain $\theta(w)=w$. The pinned twist
preserves $P$ and its upper radical by the standard subgroup transport
formulas. Conjugating by this fixed $w$ gives stability of $U^-$ as well.
