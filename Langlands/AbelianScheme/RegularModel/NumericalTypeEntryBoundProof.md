# Bounds for the entries of a positive-genus minimal numerical type

`numericalTypeEntryBound` proves `NumericalTypeEntryBoundStatement`. Its proof
uses the numerical genus formula and a short path to a maximum multiplicity
among the genus-zero indices of self-intersection \(-2w_i\).

Write \(b_i=m_iw_i\), \(d_i=-m_i a_{ii}\) and, for \(i\ne j\),
\(e_{ij}=a_{ij}/w_j\). The intersection equation reads
\(d_i=\sum_{j\ne i} e_{ij}b_j\), with nonnegative integral \(e_{ij}\).
At a \((-2)\)-index this becomes \(2b_i=\sum_{j\ne i}e_{ij}b_j\).
In particular \(b_j\le 2b_i\) across any edge from such an index, and
the \(b_i\) satisfy the concavity inequality along a path of distinct indices
with \((-2)\)-indices in its interior.

Suppose a \((-2)\)-index has maximal \(b_v=M\) among such indices and that
all vertices within distance two of it are \((-2)\)-indices. The local
intersection equations exclude a neighbor \(u\) with \(5M/6<b_u<M\).
Every neighbor \(z\) contributes at least \(M/2\) to the row for \(v\).
If the coefficient of \(b_u\) were at least two, there could be no other
neighbor, and \(e_{vu}b_u=2M\) has no integral coefficient in the given
interval. Thus the remaining contributions sum to \(2M-b_u\).
If another neighbor \(z\) has a neighbor besides \(v\), the equations give
\(b_z\ge 2M/3\), so there is no further neighbor of \(v\). Its single
contribution cannot lie between \(M\) and \(7M/6\) since \(b_z\le M\) and
\(2b_z\ge 4M/3\). If the other neighbors are all leaves, each contributes
an integral multiple of \(M/2\), again excluding the interval.

Take a shortest walk from a specified nonempty set to a vertex attaining
the maximum among the \((-2)\)-indices. Every vertex after the start is
a \((-2)\)-index when the specified set contains all other indices.
If the walk has length at least seven, the last six edges and concavity
give \(5M/6<b_u\) for the penultimate vertex \(u\), using positivity at the
start of those six edges. Shortness gives \(b_u<M\) and ensures the
distance-two neighborhood of the endpoint consists of \((-2)\)-indices.
The local result then shows that the walk has length at most six.

When there is more than one vertex, connectedness gives \(d_i>0\). The
contribution of each vertex to \(2(g-1)\) in the genus formula is
nonnegative. It is zero at \((-2)\)-indices and positive at every other
index, where minimality gives \(d_i\) at most three times the contribution.
For \(g\ge2\), take the set of non-\((-2)\)-indices as the starting set.
The first \((-2)\)-index of a shortest walk satisfies \(b_i\le6(g-1)\)
by the row at the starting vertex. Propagation along the short walk gives
\(d_i\le 2\cdot 2^6\cdot 6(g-1)\) at each \((-2)\)-index. For \(g=1\)
all vertices are \((-2)\)-indices and the starting set consists of the
vertex with \(m_i=w_i=1\). The same argument bounds every \(d_i\) by
\(2\cdot 2^6\). The row identity bounds every absolute off-diagonal
entry by the corresponding \(d_i\). For a diagonal entry and multiplicity,
the bounds follow from \(-a_{ii}\ge1\) and \(m_i\ge1\).

For a single vertex the intersection entry is zero. If \(g>1\), the genus
formula bounds the multiplicity by \(2(g-1)\), and if \(g=1\) the pointed
hypothesis makes the multiplicity one.

The numerical bounds are those of the Stacks Project, *Semistable Reduction*,
Lemmas 3.5, 3.6, 6.2 and 7.3. The proof derives them from the short walk
and local intersection equations.

The companion theorem `NumericalType.reducedGenus_le_of_hasGenus` compares
the genus formula with the Euler characteristic computed on the reduced
union. Write \(q_i=2w_i(g_i-1)-a_{ii}\) and write \(h\) for the genus
computed by \(2(h-1)=\sum_i q_i+\sum_{i,j}a_{ij}\). Then
\(2(g-h)=\sum_i(m_i-1)q_i-\sum_{i,j}a_{ij}\). The first sum is
nonnegative by minimality, including the single-vertex case with
multiplicity one. The second contribution is nonnegative by the identity
\[
 -2\sum_{i,j}a_{ij}=\sum_{i,j}a_{ij}\frac{(m_i-m_j)^2}{m_i m_j}.
\]
This follows from symmetry and the intersection equations. Equality
forces equal multiplicities along every edge, hence all are one by
connectedness and the multiplicity-one hypothesis. This gives the
numerical upper bound and equality test used with the reduced-fibre
Euler characteristic in the Stacks Project, *Semistable Reduction*,
Lemmas 11.8 and 11.9.
