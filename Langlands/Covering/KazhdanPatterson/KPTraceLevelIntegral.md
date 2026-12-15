# Smoothing at joint finite level by an adelic test

`KPTraceCoverData.traceInfiniteProjection` projects the cover onto the
infinite matrix group. Its description in terms of the infinite points of
the general linear group scheme is `traceInfiniteProjection_scheme`. Under
the rank and first Mezo hypotheses used for `traceInfiniteMap`, that map
is a section.

`exists_traceLevelIntegral` applies to the right action on the covering
automorphic quotient with finite invariant measure. Suppose every finite
place outside the selected set is tame and choose open subgroups at the
selected places. For any smooth compact kernel $\varphi$ at infinity, there
are a single adelic cover test $k$ and a positive scalar $a$ such that for
every vector $z$ fixed by the joint level,
$$\int \varphi(y) R(s(y))z\,dm(y) = \int k(x) R(x)(az)\,dx.$$
Here $s$ is the section, $m$ is the given Haar measure at infinity, and
$dx$ is the Haar measure used in `kpTraceCoverIntegral`.

By `traceJointLevel_nhds` and `exists_compactFiniteLevel_subset` choose a
compact finite level $L$ inside the image of the joint level. The section
centralizes the kernel of the projection $p$. Use `kpSplitLevel` to form the
open subgroup $W=s(\operatorname{im} p)L$ and set $k=1_W(\varphi\circ p)$.
The split projection lemmas give continuity and compact support. The test
is bi-invariant under $L$. Near one, the varying factor in an archimedean
slice belongs to $W$, so each slice is either zero or a left translate of
$\varphi$ transported to the scheme points by `plotSmoothGeneralLinearEquiv`.
This proves the smoothness assertion of `isCoverTestFunction_cut`. Finally,
$R(x)z$ is right $L$-invariant as a function of $x$. Apply
`exists_kpSplitLevel_integral` and move its Haar scalar into the vector
by complex linearity.
