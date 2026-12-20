# Centralizer of a weighted opposite sum

`Langlands.Endoscopy.SplitBC.splitCentralizer` proves `SplitCentralizerStatement`.
This verifies regularity for the split matrix representatives in AGIKMS,
[Appendix D.3 and D.5](https://arxiv.org/abs/2410.13504v3), by an elementary
calculation with a cyclic vector.

Write $d$ for the matrix size. Indexing from zero, the entry $(i,j)$ of the
negative simple vector with index $r$ is nonzero precisely when $i=j+1$
and either $j=r$ or $d-1-i=r$. The two descriptions agree at the last
symplectic root, where only one matrix unit occurs. The factor two at the
last odd orthogonal root is nonzero. There is exactly one such $r$ for each
subdiagonal position. Consequently the sum $Y$ with nonzero coefficients
has support exactly the first subdiagonal. The lemma `Pinned.opposite_skew`
gives $Y^tJ+JY=0$.

Induction on $k$ using matrix multiplication gives support exactly $i=j+k$
for $Y^k$, so $Y^k=0$ exactly when $k\geq d$. Reading the first column gives
linear independence of the powers of degrees zero through $d-1$. For $d>0$
and $M$ commuting with $Y$, choose the coefficient of $Y^i$ to be
$M_{i0}/(Y^i)_{i0}$. Then the resulting polynomial $P(Y)$ agrees with $M$ on
the first column. Both matrices commute with $Y^j$, whose first column has
just one nonzero entry in position $j$ for $j<d$. This gives agreement on
every column. In dimension zero the matrices agree by extensionality.

Suppose in addition that $M^tJ+JM=0$. Induction gives $(Y^k)^tJ=J(-Y)^k$,
so $J(P(-Y)+M)=0$. Multiplication by $J$ and `Pinned.gram_sq` yield
$P(-Y)=-M$. Therefore $2M=P(Y)-P(-Y)$ lies in the span of the odd powers,
and two is invertible. Conversely each odd power commutes with $Y$ and
satisfies the infinitesimal isometry condition. The odd powers of degree
below $d$ form an independent subfamily of size $n$, giving the dimension.
