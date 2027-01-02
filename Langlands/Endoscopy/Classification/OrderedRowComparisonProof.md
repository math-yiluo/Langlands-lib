# One multiplier for the source and the ordered product

`orderedRowComparison` proves [OrderedRowComparisonStatement](OrderedRowComparison.md).
Eliminating `Datum.Based` in `Based.agree` exposes a provisional Levi
datum and its calibration. Applying [orderedPinning](OrderedPinningProof.md)
gives an `Agreement` for the calibrated datum on the whole graph of
`Along`. In particular the two reduced factors agree at each graph point.

For the given common row, let $x_i$ and $y_j$ be the matching pairs
in the Levi and ambient fibres at `lower` and `upper`. The three lists
in `common` are exactly the lists at `lower`. Apply
[orderedCoefficients](OrderedCoefficientsProof.md) to each presentation
with its discriminant identities. Writing $k_L,k_G$ for the two fibre
scales and $D_L,D_G$ for the reduced factors, `Fibre.Reads` gives source
coefficients $k_L D_L(x_i)$ and $k_G D_G(y_j)$. Every joint target
coefficient on its respective side is $k_L$ or $k_G$. Each scale is the
arbitrary class scale divided by the target discriminant multiplier.

`Agreement.restriction` uses the graph map $i\mapsto (x_i,y_{e(i)})$.
The given rational conjugacy proves the source condition of `Along`.
Since `upper` is the auxiliary inclusion of `lower`, the identity
conjugator proves its target condition. `reindex` pulls the common
bifactor back along this graph map and the ambient bifactor back along
$j\mapsto y_j$. Both maps retain repeated occurrences. The graph's
`rightRoots` and `rightCycles` give exactly the two restrictions along
$e$. By `reindex_factor`, multiplying a pulled back factor by a constant
unit preserves its ratios, so the two source coefficients are factors
for these bifactors.

Set $c=k_L/k_G$. When the source is nonempty, choose any $i$. The
absolute equality at its graph point gives the base equality in
[RestrictionFactors](OrderedRestriction.md),
$$
k_L D_L(x_i)=c\,k_G D_G(y_{e(i)}).
$$
For an empty source the base condition is vacuous. In either case the
ordered product identity follows from $k_L=c\,k_G$ at every pair and
its image under $q$. This uses no decomposition of $q$ into separate
bijections on the two lists.
