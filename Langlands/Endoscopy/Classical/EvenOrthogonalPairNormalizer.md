# The normalizer of the standard torus and Borel in even dimension

`Langlands.Endoscopy.EvenOrthogonal.pairNormalizerStatement` proves
[`PairNormalizerStatement`](EvenOrthogonalParabolicStatement.md) for every
field $F$ of characteristic zero, $m\ge 0$ and $d\in F^\times$. Write
$G$ for the full orthogonal group of the [rational form](EvenOrthogonal.md),
$G^\circ$ for its determinant-one subgroup and $B^\circ,T^\circ$ for
[`standardBorel` and `standardTorus`](EvenOrthogonalParabolic.md). The
simultaneous normalizer $T$ in $G$ satisfies

$$T\cap G^\circ=T^\circ,\qquad T=T^\circ\sqcup T^\circ\epsilon.$$

For any extension $K/F$ and $r\in K$ with $r^2=d$, an element $g\in G$
belongs to $T^\circ$ exactly when `sourceMatrix r g` is diagonal.

These field-point formulas realize the normalizer comparison in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.1–1.2, pp. 16–17. The source takes a local field and identifies
$T/T^\circ$ with $G/G^\circ$. Its §A.3, pp. 140–141, gives the antidiagonal
pairing and middle swap. The proof below uses only the algebraic coordinates
and concerns the pair of subgroups without a choice of simple root vectors.

## Recovering the common flag over the ground field

Let $B$ denote the pairing. Fix a common flag space $U=U_k$, the span of
the first $k$ left axes, $0\le k\le m$. The key observation in `flag_unique`
is that $U$ is the unique $B^\circ$-stable totally isotropic subspace of its
dimension. For $u\in U$ and $z\in U^\perp$, consider the linear map

$$Sx=x+2B(x,u)z-\bigl(2B(x,z)+2B(x,u)B(z,z)\bigr)u.$$

Expanding the pairing and using $B(u,u)=B(z,u)=0$ gives an isometry.
Here the proof uses [nondegeneracy](EvenOrthogonalGeometry.md) to obtain
invertibility. By [total isotropy of the common flag](EvenOrthogonalFlagProof.md),
every vector of any common flag space pairs to zero with $u$. Thus $S$ fixes
all steps contained in $U$ and changes vectors of every larger step by
multiples of $u$. Its square has determinant one since an isometry has
determinant $\pm1$. Hence $S^2\in B^\circ$, with

$$S^2x=x+4B(x,u)z-\bigl(4B(x,z)+8B(x,u)B(z,z)\bigr)u.$$

Suppose $W$ has the required dimension, stability and isotropy. If $U\subseteq W$,
equality follows by dimension. Otherwise choose $u\in U\setminus W$. For
$x\in W$ take $z$ to be the first rational middle basis vector. It lies in
$U^\perp$ and $B(z,z)=2$, so

$$0=B(x,S^2x)=-16B(x,u)^2.$$

Thus $B(x,u)=0$. Now let $z$ range over $U^\perp$. The vector
$x-S^2x=4B(x,z)u$ lies in $W$, forcing $B(x,z)=0$ since $u\notin W$.
This puts $W$ in $(U^\perp)^\perp=U$, again giving equality by dimension.

For $g$ normalizing $B^\circ$, the space $gU$ satisfies these conditions
because $g^{-1}bg$ preserves $U$ for every $b\in B^\circ$. In particular
a determinant-one normalizer belongs to $B^\circ$ (`normal_borel`).

## The diagonal criterion

The involution `reversal` exchanges the left and right hyperbolic axes and
acts by $(x,y)\mapsto(x,-y)$ on the middle plane. Denote it by $w$. It
exchanges the common flag and its opposite, so $g\in T^\circ$ exactly when
both $g$ and $wgw$ belong to $B^\circ$.

First suppose $K/F$ is Galois. In the coordinates $(x+ry,x-ry)$ the matrix
of $w$ is the polar matrix $J$, which exchanges each index $i$ with $i^*$
of complementary position $2m+1-\operatorname{position}(i)$. Write
$A$ for `sourceMatrix r g`. By [the split flag criterion](EvenOrthogonalSource.md),
when $g\in T^\circ$ both $A$ and $JAJ$ are upper triangular. Thus $A$ is
diagonal. Conversely, if $A$ is diagonal, the $(i,i^*)$ entry of $A^tJA=J$
gives $A_{ii}A_{i^*i^*}=1$. Multiplication over one half of the indices gives
$\det A=1$. The determinant comparison gives $g\in G^\circ$, and applying
the flag criterion twice proves $g\in T^\circ$.

For general $K$, the roots $r,-r$ generate a splitting field $L$ of the
separable polynomial $X^2-d$ inside $K$. The change-of-basis matrix and its
inverse map to their counterparts over $K$ under $L\hookrightarrow K$
(`source_map`). This inclusion preserves and reflects entrywise vanishing,
so the same criterion holds over $K$.

## From triangularity to the two cosets

Take $g\in T\cap G^\circ$ and work over an algebraic closure of $F$. The
flag argument makes $A$ upper triangular with nonzero diagonal. For any
$t\in T^\circ$ write $D,E$ for the split matrices of $t,gtg^{-1}$. Both are
diagonal. Comparing diagonal entries in $AD=EA$ gives $D=E$.

For each hyperbolic pair, including the middle one, change the signs of both
axes and fix all other axes. This diagonal matrix preserves $J$, is Galois
fixed and commutes with the middle swap. By the rational image part of
[`sourceStatement`](EvenOrthogonalSource.md) it comes from an $F$-point,
which belongs to $T^\circ$ by diagonality. Commutation with these matrices
forces the entries of $A$ between different pairs to vanish. Within each
pair the block is upper triangular, say
$\left(\begin{smallmatrix}a&b\\0&c\end{smallmatrix}\right)$. Isotropy of its second column gives $2bc=0$.
Since $c\ne0$, this kills $b$ as well. This argument includes $m=0$, when
there is just the middle pair. Thus $g\in T^\circ$.

Conversely $T^\circ$ normalizes both itself and the Borel containing it.
The reflection $\epsilon$ preserves both flags and normalizes the special
orthogonal group, hence belongs to $T$. By the [determinant decomposition](EvenOrthogonalComponentProof.md),
every $g\in T$ of determinant $-1$ has the form $h\epsilon$ with
$h\in G^\circ$. Cancelling $\epsilon$ puts $h$ in $T\cap G^\circ=T^\circ$.
The two cosets have opposite determinants.
