# Diagonal entries and one extra eigenvector

`matrixLowerRank` proves `MatrixLowerRankStatement`. Write $n$ for the
size of the index set, and let $x,h,f$ be $n$ by $n$ matrices over a
field of characteristic zero with $[x,f]=h$, $[h,x]=2x$, $[h,f]=-2f$ and
$x^k=0$ for some $k<n$.

`SplitLowerRank.large_kernel`, applied to the linear map of $x$ on the
column space, gives $\dim\ker x>1$ from the vanishing power. Then
`SkewRank.diagonalize` supplies an invertible matrix $P$ and integer
weights $w_i$ with $hP=P\operatorname{diag}(w_i)$, together with two
distinct indices $i,j$ whose weights lie in $\{0,1\}$. Order them so
that $w_i-w_j$ is zero or one.

Let $W_r$ be the eigenspace of the commutator with $h$ on the full
matrix space for the eigenvalue $r$. If $D=\operatorname{diag}(w_i)$
and $[D,X]=rX$, then $PXP^{-1}\in W_r$. Every diagonal matrix has
commutator weight zero with $D$, and the matrix unit $E_{ij}$ has
commutator weight $w_i-w_j$. So the map sending a diagonal $\delta$ and
a scalar $c$ to $P(\delta+cE_{ij})P^{-1}$ lands in $W_0+W_1$. It is
injective because $E_{ij}$ is off the diagonal and conjugation by $P$
is injective. Hence $\dim(W_0+W_1)\ge n+1$; this is the private lemma
`MatrixLowerRank.many`.

The adjoint operators $\operatorname{ad}x,\operatorname{ad}h,\operatorname{ad}f$
satisfy the same triple relations, and $\operatorname{ad}x$ is
nilpotent since $x$ is. By `sl2Kernel` the kernel of $\operatorname{ad}x$
has dimension $\dim W_0+\dim W_1$, which is at least $\dim(W_0+W_1)$.
Rank–nullity on the matrix space of dimension $n^2$ gives
$\operatorname{rank}(\operatorname{ad}x)\le n^2-n-1<n(n-1)$.
