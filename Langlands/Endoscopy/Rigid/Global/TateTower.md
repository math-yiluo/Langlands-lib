# Inflation of the common class in Tate's diagram

Write \(E\subseteq L\) for the fields of indices \(i\le j\), and
\(p:Q_j\to Q_i\) for the map of finite Galois groups. `TateTower.weighted`
takes the product of entries over the fibre of \(p\) over the chosen
representative of each place at the smaller level. It uses the same
representatives as `Index.fiberProd` and works in any commutative monoid.
Its application to idèles realizes the dual of \(p_{L/E}\) on the middle
component of Tate's diagram in Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.1.

All fibres have size \([L:E]\). Indeed `card_kernel` sums their common
size to get \(|Q_j|\), expresses the two group orders as field degrees
and cancels \([E:F]\). Thus on a Tate value with common class \(z\) the
product has common class \(z^{[L:E]}\). For ratios, divide the entries
by the entry at a reference place before taking products. This changes
every product by the same factor. The resulting principal idèles have
generators given by the corresponding products of the original ratio
generators. This proves `presents_weighted`. In the opposite direction,
`presents_lower` uses the compatibility of principal idèles with inclusion
to see that the smaller ratios are unchanged on extending the coefficients.

`restrict` identifies the quotient on Galois groups with restriction of
automorphisms by evaluating both on elements of \(E\) in the fixed algebraic
closure. In `global_comparison` the inflation law in `tateFamily_spec`
therefore supplies a cochain comparing the included common class of the
smaller fundamental cocycle with the common class of the weighted product
of the larger one.

`ratios_of_entries` uses this global comparison and
`RatioCorrection.comparison` to obtain the equation on geometric ratios
from a comparison of the idèle entries. It assumes that latter comparison
as a hypothesis.
