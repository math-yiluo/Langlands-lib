# The determinant embedding on diagonals and its coroot pairing

`determinantOneDiagonalEmbedding` appends the inverse of the product of the
entries of a unit tuple. For field units, `determinantEmbedding_diagonalUnits`
identifies this operation with the restriction of the determinant embedding
of \(\mathrm{GL}_r\) to diagonal matrices. Its simple coroot coordinates
are the prefix products \(x_i=\prod_{a\le i}t_a\).

For a bilinear symbol \(b\), let \(x_i\) and \(y_i\) be the prefix products
of \(t\) and \(s\). In `corootProductFactor`, the same-index factor
\(b(x_i,y_i)\) and the inverse neighboring factor \(b(x_i,y_{i+1})^{-1}\)
combine to \(b(x_i,s_{i+1})^{-1}\). The last factor is
\(b(\det t,\det s)\). Expanding each prefix symbol and reindexing the
finite products proves `corootProductFactor_diagonal`.
With \(b=H^{-1}\), this is `torusPairing H (-1)`, the diagonal pairing
for the raw determinant pullback.

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*, §3,
Lemma 1 and its proof, printed pp. 146–147 (PDF pp. 16–17), compute
the coroot coordinates and the diagonal pairing in this way. Kazhdan
and Patterson, *Metaplectic forms*, §0.1, printed p. 43 (PDF p. 10),
give parameter \(-1\) for the embedding with one appended inverse
determinant.
[Banks–Levy–Sepanski](https://doi.org/10.1515/crll.1999.507.131),
[Kazhdan–Patterson](https://doi.org/10.1007/BF02698770)
