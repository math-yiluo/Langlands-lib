# The regular split centralizer and its logarithmic coordinate

Let $F$ be a number field, $N$ the determinant-norm-one group of adelic
matrices of size two, and $\Delta$ its principal rational subgroup. Write
$Z$ for `ordinaryDiagonal`, the subgroup of diagonal matrices in $N$.
`diagonalIdeles` gives continuous injective coordinates $(u_0,u_1)$ on $Z$.
The subgroup $\Lambda=\Delta\cap Z$ in $Z$ consists of `rationalDiagonal`
applied to pairs in $(F^\times)^2$. Both entries are retained.

For distinct $s_0,s_1\in F^\times$, `centralizer_rationalDiagonal` identifies
$Z$ with the centralizer in $N$ of the rational diagonal with these entries,
using the twisted centralizer with identity twisting. In the commutation
equation the off-diagonal entries are annihilated by the image of a nonzero
difference of eigenvalues. This image is a unit in the adèle ring, so those
entries vanish. The diagonal range criterion then applies. Conversely $Z$
is commutative by its idèle coordinates. To characterize $\Lambda$, the
proof uses injectivity of the rational embedding on matrix entries to test
diagonality over $F$.

The continuous additive function `diagonalDegree` on $Z$ is
$d(x)=\log |u_0|$. It vanishes on $\Lambda$ by the product formula, and
`diagonalFlow` lifts the line `splitAxis` to $Z$ with $d(a(t))=t$.
`exists_compact_diagonal_reduction` supplies a compact set $B\subseteq Z$
of degree zero such that for every $x\in Z$ there are $\gamma\in\Lambda$
and $y\in B$ with
$$
\gamma x=a(d(x))y.
$$
Indeed $a(d(x))^{-1}x$ has degree zero, so both entries have norm one by
the determinant condition. Move each into the compact set of representatives
from `NormOneIdeleClass.exists_isCompact_fundamentalSet` by a principal
idèle. The continuous diagonal image of the product of the two compact sets
gives $B$. This puts the noncompact part of the rational centralizer quotient
in a single real coordinate for the split orbital calculation.
