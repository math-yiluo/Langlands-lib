# Speh products as quotients of the weight rows

`Langlands.Endoscopy.TwistedGL.unitaryStringRows` proves
[`UnitaryStringRowsStatement`](UnitaryStringRows.md). The setting is the
p-adic general linear Levi in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §3.3, pp. 66–69, especially the construction of
\(\mathcal I_\psi^M\) before Lemma 3.3.1. The registered PDF is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Fix a Levi block \(i\) and suppress this index. Write \(\tau_j\) for its
discrete series, \(d_j\) for the string lengths, and \(\nu=|\det|_F\).
The exponents are \(s_{jk}=(d_j-1)/2-k\) for \(0\le k<d_j\), using
zero-based indices. For each distinct weight \(a\), let \(U_a\) be the
normalized product of the \(\tau_j\) contributing at \(a\), in summand order.
For **every** choice of Speh quotients \(J_j\) of the centered strings,
the proof gives a surjective intertwiner
\[
   \mathop{\times}_{a\ \mathrm{decreasing}} \nu^a U_a
      \longrightarrow \mathop{\times}_j J_j
\]
with irreducible unitarizable target. The argument identifies the quotient
by its multisegment. It needs no choice of normalized intertwining operators,
so the supplied additive character and Haar measure play no role.

## The weight blocks and the product

`Strings.temperedWeights` applies `squareIntegrableBlockInduction` to the
family indexed by `levelRefinement` at each weight. The block has positive
rank by construction. The theorem gives irreducibility and temperedness of
\(U_a\), and `CuspidalSupport.cuspidalEmbedding` gives admissibility from
irreducibility. Separately, `spehExistenceUniqueness` and choice give a
simultaneous family of Speh quotients over all blocks and summands.

For an arbitrary such family, `Strings.spehRowQuotients` uses irreducibility
from `IsSpeh` and unitarizability from `spehUnitarizability`.
`bernsteinUnitaryProductIrreducibility` gives both properties for the
product \(\pi=\mathop{\times}_j J_j\). Choose a segment \(\Delta_j\) with
special head \(\tau_j\) by `SpehDatum.exists_segmentHead`.
`SpehDatum.IsSpeh.isLanglandsHead` identifies the multisegment of \(J_j\).
Since the product is irreducible, `irreducibleLanglandsHeadProduct` gives
\(\pi\) as a Langlands head for the sum
\[
   \mathfrak m = \sum_j\sum_{k=0}^{d_j-1}\{\nu^{s_{jk}}\Delta_j\}.
\]

## Reading the same multisegment by weight

`Strings.sumByWeight` compares the two finite sums for any function of
summand and exponent with values in an additive commutative monoid.
`levelIndex` enumerates the fine positions with one fixed doubled weight.
Summing over `levels` counts every fine position once by
`Finset.sum_fiberwise_of_maps_to`. The equivalence `fineLabel` recovers
\((j,k)\), and dividing the integer weight \(d_j-1-2k\) by two in \(\mathbb R\)
gives \(s_{jk}\). Applying this identity to the singleton multiset
\(\{\nu^a\Delta_j\}\) preserves all multiplicities, including coincident
segments from distinct summands.

`quotientOfGroups` flattens the list of groups, keeping all members of a
group consecutive. The exponents are weakly decreasing by `levels_strictAnti`
and `BlockShape.flattenOuter_mono`. The equivalence `flattenBlockEquiv`
identifies the multiset of the flattened list with the double sum by weight.

For this list, `quotientInWeightOrder` uses
`segmentConstituentRealTwistCompatibility` to put the special heads
\(\nu^a\tau_j\) on the segments \(\nu^a\Delta_j\). Each has unitary exponent
\(a\) because removing the twist recovers \(\tau_j\).
`A6ii.isPrecedenceOrdered_of_antitone` therefore gives precedence order.
`orderedSegmentHeadProductIndependence` identifies this induced representation
with the one witnessing that \(\pi\) is a Langlands head of \(\mathfrak m\).
Transporting the head yields the required irreducible quotient of the flat
product.

Finally, `flattenTwistedGroups` uses `Parabolic.flattenedProductInducedEquiv`
for induction in stages. The inverse of `normalizedProductDeterminantTwistIso`
on each group replaces the product of its twisted factors by \(\nu^a U_a\).
Transport of the quotient along this isomorphism gives the displayed map for
the specified row. Applying the argument in each Levi block proves the
statement, including the vacuous case of an empty Levi block list.
