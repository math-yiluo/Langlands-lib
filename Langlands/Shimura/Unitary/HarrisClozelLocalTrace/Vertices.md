# Ordering lattice classes and removing earlier overlaps

A `Vertex` is represented by a coset modulo \(K=\mathrm{GL}_n(\mathcal O)\)
after a central scalar shift. In positive rank the sum of the Cartan
coordinates then lies in \([0,n)\). Right multiplication by \(K\) and
scalar shifts preserve the vertex and its conjugated principal subgroup.
The rank-zero group is trivial. `before` orders vertices by the height of
a representative, breaking ties by a well-order. A neighbour is obtained
in an integral basis by a diagonal step of zeros and ones. Compactness
and openness of \(K\) give finiteness of the neighbour set.

Take a fixed principal level \(d\ge3\). Relative to a common vertex, all
neighbour subgroups lie between levels \(d+1\) and \(d-1\). Since
\(d+1\le2(d-1)\), their projections commute by [Congruence](Congruence.md).
An intermediate subgroup contained in the product of two endpoint groups
allows insertion of its average between the endpoint averages.

`displacement` applies [Position](Position.md) to a representative \(X\)
of \(x\) and a matrix \(y\). Any threshold lowering height gives an earlier
neighbour with just such an insertion by `step_between`. In the absence of
one, every gap \(t\) of the Cartan vector of \(y^{-1}X\) satisfies
\(t^2-|t|\le\operatorname{height}(y)-\operatorname{cost}(x)\).
If the vertex of \(y\) is earlier, all gaps would have size at most one,
so that vertex itself would be an eligible neighbour. This proves `overlap`
and defines `splitAt` using [Blocks](Blocks.md). For a nonzero product of
the block at \(x\) and the average at \(y\), insertion would kill the
product. Hence `block_displacement` gives the same gap bound.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
