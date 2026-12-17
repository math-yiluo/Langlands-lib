# Uniform truncation for bounded local defects

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.7,
pp. 102–104, uses finitely many root valuation strata to bound the
codimension of a locus with fixed total defect. These statements give
the local finiteness and the common jet level for geometric points,
using the cutoff from Goresky–Kottwitz–MacPherson, *Codimensions of
root valuation strata*, Theorem 8.2.2(1), p. 19.

Fix basic invariants $F$ and a primitive rotation $\xi$ at level $|W|$.
`defectLabels F ξ δ` keeps all nonempty labels satisfying
$$
\sum_i m_i=\operatorname{ord}(w)(2\delta+c_w).
$$
Weyl translates can give the same stratum. `DefectLabelsStatement`
identifies the geometric condition `HasSplitDefect` with membership in
one of these strata after extending the generators. The identification
uses the cameral conductor, the order of the discriminant and descent
of nonemptiness from the extension field.

`UniformStrataStatement` provides a rotation and a finite set of labels
for all $0\leq\delta\leq B$. For character rank $n$ use the single level
$$
N=2(B+n)+1 .
$$
Indeed $e=\delta+c_w\leq B+n$ and each root order is bounded by the
displayed sum. At this level each label has a locally closed realization
of codimension at least $\delta+1$ when $\delta>0$. For every
algebraically closed extension of the ground field, the corresponding
jet loci detect exactly the arcs of defect $\delta$. The codimension
bound therefore applies to the scheme point of any such jet, including
points with positive residue field transcendence degree.
