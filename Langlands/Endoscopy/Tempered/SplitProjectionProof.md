# Triangular projection for the regular trace pairing

`Langlands.Endoscopy.SplitBC.splitProjection` proves
[`SplitProjectionStatement`](SplitProjectionStatement.md) for the split
symplectic and split odd special orthogonal Lie algebras, including rank
zero. Let $F$ be a field of characteristic zero with a topology. Let $X$
be the given Lie algebra element $\sum_i c_i Y_i$, where the $Y_i$ are
`negativeSimple` and every $c_i$ is nonzero. The proof constructs
$q$ and $d$ on `lieSpace` by taking the strictly upper triangular part
and the commutator $d(m)=[X,m]$, respectively.

## The two maps

Write $J$ for the antidiagonal Gram matrix and $s_i=J_{i,\operatorname{rev}i}$.
The equation $m^tJ+Jm=0$ in position $(j,\operatorname{rev}i)$ reads
$$
m_{ij}s_i+s_jm_{\operatorname{rev}j,\operatorname{rev}i}=0.
$$
The two entries of $m$ lie strictly above the diagonal simultaneously
because reversal reverses the order. Thus $q$ preserves this equation.
The coordinate rule makes $q$ linear and idempotent. Each output entry is
an input coordinate or the constant zero, so $q$ is continuous for the
induced matrix topology without any continuity assumption on field operations.

For infinitesimal isometries $u,v$, applying their defining equations in
turn gives $(uv)^tJ=Jvu$. Subtracting the identity with the factors
exchanged shows that $d$ takes values in `lieSpace`. Linearity follows
from bilinearity of matrix multiplication.

## Trace and complementary directions

For $\beta(u,v)=\operatorname{tr}(uv)$, cyclicity of the trace gives
$$
 B(m,y)=\beta(d(m),y)=\operatorname{tr}(X[m,y])=-B(y,m).
$$
By `Principal.opposite_shift` in [SplitCentralizerProof](SplitCentralizerProof.md),
$X_{ij}\ne 0$ exactly when $i=j+1$. Hence $\operatorname{tr}(Xu)$ depends
only on the first superdiagonal of $u$.

Fix such adjacent indices $j,i$. In position $(j,i)$ the product
$(qm)y$ retains the terms $m_{jk}y_{ki}$ with $j<k$. These are exactly
the terms of $m(y-qy)$ since $j<k$ is equivalent to $i\le k$. Likewise
$y(qm)$ retains $y_{jk}m_{ki}$ for $k<i$, equivalently $k\le j$, just
as $(y-qy)m$ does. Subtracting and taking the trace against $X$ yields
$$
 B(qm,y)=B(m,y-qy).
$$

## Kernel conditions

If $d(m)=0$, then $m$ commutes with $X$. By `Principal.commute_poly` it
is a linear combination of powers of $X$. By `Principal.power` a nonzero
entry of $X^k$ requires $i=j+k$, so every power is lower triangular and
$qm=0$. Finally, if $qm=0$, all first superdiagonal entries of $m$ vanish.
The same trace calculation gives $\beta(X,m)=0$.
