# Uniform contraction and Levi conjugacy on a block ray

`Langlands.GeneralLinear.BlockShape.blockRay` proves
[`BlockRayStatement`](BlockRay.md). Let $S$ be a compact subset of the block
Levi and let $C_k$ be its left translate by the block scalar with entries
$a_i(k)$. Write $v$ for the multiplicative valuation and $q=v(\pi)$ for
the value of the chosen uniformizer, so $0<q<1$.

## One bound for all translates on a tail

For $x,y\in C_k$ and $i<j$, the key bound is
\[
 v\big((x_{ii})_{rs} ((y^{-1})_{jj})_{tu}\big)\le q.
\]
In `uniform_entry`, fix four matrix indices. For $p,p'\in S$, the product
of an entry of $p$ and an entry of $(p')^{-1}$ is continuous in the pair.
Multiplying this product by $z$ gives zero at $z=0$. The ball $v<1$ is
open and equals the ball $v\le q$ by discreteness. Compactness of
$S\times S$ therefore gives a single neighborhood of zero in which the
bound holds for every pair.

For the entries in the display, the scalar factor is $z=a_i(k)/a_j(k)$.
Each such ratio tends to zero. As there are only finitely many choices of
blocks and entry indices, `uniform_pairs` gives the bound for all of them
on one tail of the ray. The tail is independent of the principal level.

## A block estimate and its fixed points

Suppose every entry of $D_{ij}$ has value at most $c$. Since $x$ and $y$
are block diagonal, each entry of $(x D y^{-1})_{ij}$ is a sum of terms
\[
 (x_{ii})_{rs}(D_{ij})_{st}((y^{-1})_{jj})_{tu}.
\]
`block_bound` expands both products and applies the nonarchimedean sum
inequality. For $i<j$ each term has value at most $qc$, so the same holds
for the sum. The proof needs the pair bound only for nonzero entries of
$D_{ij}$. For $i>j$, applying the bound to $y,x$ in blocks $j,i$ and
commuting the two scalar factors gives the estimate for $(x^{-1} D y)_{ij}$.

If $x g = g y$, then $x g y^{-1}=g=x^{-1} g y$. In each off-diagonal
block, `fixed_block_zero` takes $c$ to be the largest entry value of that
block of $g$. The appropriate estimate gives $c\le qc$, hence $c=0$.
Thus every conjugator belongs to the Levi.

## Principal levels and convergence

For $g$ in the upper radical take $D=g-1$ and $y=x$. Only strictly upper
blocks of $D$ can be nonzero, so forward conjugation improves the bound
from $c$ to $qc$. For the opposite radical the lower blocks give the same
improvement under inverse conjugation. Each radical is closed under
inversion, so the calculation applies to $g^{-1}-1$ as well. By
`mem_level_iff` these two bounds with $c=q^d$ characterize membership in
`rankPrincipalLevel` at depth $d$. Thus `level_succ` raises the depth to
$d+1$, including when $d=0$. At rank zero the group is trivial.

For arbitrary $g$ in the upper radical, `eventually_bound` gives a common
bound $q^e$ for the entries of $g-1$ and $g^{-1}-1$ with $e$ an integer,
possibly negative. The Levi normalizes the radical, so `pow_bound` iterates
the estimate to give $q^{e+r}$ after $r$ conjugations by a fixed $x$.
Every identity neighborhood contains a positive principal level of some
depth $d$ by `exists_pos_rankPrincipalLevel_subset`. Once $e+r\ge d$, the
conjugate lies in this level. This proves convergence to the identity.
