# The three-coordinate unitary subgroup

A `Wall.Heisenberg.Triple n` specifies distinct indices $i,j$ with $j$ fixed by reversal. This internal construction places the special unitary group `SU21.group ℝ ℂ` for a multipliable root in the quasi-split unitary group of the signed antidiagonal. Either ordering of $i,j$ is allowed.

Write $r(k)=n-1-k$ and $s_k=(-1)^k$. The three indices $i,j,r(i)$ are distinct, and $2j=n-1$ gives $s_{r(k)}=s_k$ for every $k$. The columns of `corner` are
$$
C=(e_i, e_j, -s_j s_i e_{r(i)}).
$$
Their disjoint supports and squared signs give $C^*C=1$. For the ambient signed antidiagonal $J$ and the three-dimensional Gram matrix $B$ with antidiagonal $(1,-1,1)$, multiplying the three columns separately gives $JC=C(-s_j B)$. The same parity computation makes $J$ Hermitian.

`Triple.hom` extends the action by the identity off these columns. Complex conjugation agrees with the real quadratic involution, so the defining equation for the special unitary group implies preservation of $-s_j B$. The form extension lemma in `ArchimedeanWallHeisenbergCorner` gives preservation of $J$. The criterion `QuasiSplitUnitary.mem_groupOf_iff_conjTranspose` identifies this with membership in the ambient group. Continuity and multiplicativity are inherited from the general linear group extension.

For `compact_unitary`, the block on the negative plane respects adjoints, multiplication and the identity, hence its special unitary input gives an ordinary unitary matrix. Extension preserves this identity too.
