# Grouping the strings in a Levi block by weight

In §3.3, pp. 66–69 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, the summands of a parameter on a general linear factor
give a collection of centered strings. The Levi for the standard module
groups their terms by distinct weights. `WeightGroupingStatement` expresses
the resulting induction in stages over a p-adic field, allowing arbitrary
smooth representations for the individual summands.

## Two orders in one Levi block

Fix a block \(i\) in `Strings B`. Write \(d_j\) for the degree and \(m_j\)
for the dimension of summand \(j\). `stringShape` has blocks \(d_jm_j\).
`stringRefinement` divides each into \(d_j\) blocks of size \(m_j\).
`fine` lists all these smaller blocks in string order, and `fineLabel`
recovers the pair \((j,k)\) for \(0\le k<d_j\). Its `stringExponents`
entry is
\[
  s_{jk}=(d_j-1)/2-k.
\]
For a family `Series` of smooth representations \(\tau_{ij}\) of
\(\mathrm{GL}_{m_j}(F)\), `repeatedSeries` puts \(\tau_{ij}\) at every
position of string \(j\). `spehDatum` records the same representation
and the length \(d_j\) for use with the Speh construction.

The levels in `OrderedBlocks` are the distinct **doubled** weights.
`rowWeights` divides them by two. For each level \(a\), `atLevel` selects
the fine indices of that level and `levelIndex` enumerates them in increasing
order. Their sizes sum to the width of the level, giving `levelRefinement`.
`weightBlocks` forms the normalized product of the corresponding
\(\tau_{ij}\) in this order, before applying the common twist.

## Statement

For every such family and every \(i\), some permutation \(r\) reading
the fine list in weakly decreasing order of \(s\) gives an isomorphism
between two representations of the original block. On one side is the
normalized product of the weight blocks twisted by their `rowWeights`.
On the other is the normalized product of the individual terms
\(\tau_{ij}|\det|^{s_{jk}}\) in the order read by \(r\). Lean uses
\(r^{-1}\) in the permutation action because \(r\) maps new positions to
old ones. Only the existence of a compatible order is asserted, including
when several strings meet at the same weight.
