# Support of products on bounded sets of heights

The motivating application is the passage from local almost compact
representatives to products in Arthur, *A stable trace formula III.
Proof of the main theorems*, pp. 28 and 39–40. The support estimates here
are derived for functions on the groups, before taking orbital integrals.

`heightSupport Z H` consists of functions \(f\) such that, for each
compact set \(K\) of heights, there is a compact \(C\) with
\[
  \operatorname{tsupp}(f)\cap H^{-1}(K)\subset Z C .
\]
This uses closed support and the same compact containment convention
as `TraceFormula.Ordinary.HasCompactSupportModulo`. Taking a singleton
gives the estimate on a fibre. With continuous height in a \(T_1\)
space and compact \(Z\) in a topological group, the intersection is
itself compact. `heightSupport_bot_fibre` covers trivial central data.
A bound for a continuous projection of the height implies the bound
for the original height by taking the image of \(K\).

The distinction between these conclusions matters for the central data
on pp. 8–9. For a nonzero value of a unitary equivariant function at \(x\),
the entire central orbit of \(x\) lies in the support. If \(U\) is a
closed subgroup of \(Z\) preserving the height of \(x\), compactness of
the support on this fibre implies compactness of \(U\). Indeed, right
translation of the compact set by \(x^{-1}\) contains \(U\). This is
`compact_of_equivariant_fibre`. Thus the containment modulo the centre
cannot in general be upgraded to literal compactness in the presence
of a noncompact closed subgroup in the height kernel.

For `heightSupport_product`, take continuous \(H_i:M_i\to A\) in a
common topological abelian group, invariant under left translation by
\(Z_i\). Such heights can be obtained by projecting away central
directions. At \(v\) require the above estimate for \(H_v\), and
elsewhere require compact support modulo \(Z_i\). If the sum of heights
lies in \(K\), then on the closed support of the product
\[
  H_v(x_v)\in K-\sum_{i\ne v}H_i(C_i)
\]
for compact sets of representatives \(C_i\) for the other supports.
The right side is compact as a continuous image of a compact product.
The estimate at \(v\) now gives the missing compact set. The product
support and set multiplication lemmas from `TraceFormula.Ordinary.Products`
give the conclusion for `sumHeight` modulo \(\prod_i Z_i\).

`singlePlaceSpan_le` reduces containment of the entire span to the
product estimate, using one changed factor. This gives
`singlePlaceSpan_le_heightSupport` and, by the product character formula,
`singlePlaceSpan_le_equivariant`. The exceptional estimate must hold at
the projected height used in the sum. A bound on individual local
height fibres alone does not supply this hypothesis.
