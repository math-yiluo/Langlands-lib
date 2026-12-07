# An exponent shift for an adjacent archimedean intertwining integral

`AdjacentCompactExponentShiftStatement` concerns the multiplier
`exponentWeight` that changes inducing exponents while keeping the compact
restriction fixed. Let \(\sigma\) exchange two adjacent slots of a block
shape \(B\), and let \(d\) have equal entries in those slots. For every
inversion coordinate \(x\) and every \(g \in \mathrm{GL}_N(F)\) the two
weights agree:
\[
E_{B,d}(w_\sigma^{-1}n(x)g) = E_{\sigma B,\,\sigma d}(g).
\]
The field \(F\) is real or complex, represented by `RCLike F`.

The shift descends to the shape obtained by merging the exchanged blocks.
Under a consecutive refinement, the block flat weight is the singleton
weight with the exponent repeated on each block. This observation
relates both fine shapes to the merged shape, whose determinant character
is trivial on the signed Weyl representative. The inversion radical has
trivial Levi projection in the permuted fine shape.
