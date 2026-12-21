# Clearing character denominators in graded triangular equations

`Langlands.Endoscopy.Weighted.Unramified.TorusCancellation.triangularWalls`
proves [`TriangularWallsStatement`](TriangularWalls.md) by combining
`primitiveWalls` and `triangularOutput`. The statement page explains how
these algebraic assertions arise from the unipotent substitution in
Mœglin–Waldspurger, vol. 1, II.1.5. The argument here starts from the
specified triangular equations. It uses the character identities and
`space_induction` from [TorusCancellationProof](TorusCancellationProof.md).

## Primitive factors

For a nonzero integral character $\beta$, `Finset.extract_gcd` writes
$\beta=m\alpha$, where $m$ is the normalized gcd of the coordinates and
$\alpha$ has gcd one. A nonzero coordinate ensures $m>0$. Applying
`Finset.gcd_eq_sum_mul` to $\alpha$ gives a cocharacter $\nu$ with
$\sum_i\alpha_i\nu_i=1$, exactly the condition `Primitive α`.

Write $t=b^\alpha$ for the value of the character. By `torusEval_zsmul`
and `geom_sum_mul`, for every torus point $b$ we have
$$
b^\beta-1=\left(\sum_{j=0}^{m-1} t^j\right)(t-1).
$$
The sum is continuous by continuity of the character. At the identity
it equals $m$ in the field, which is nonzero by characteristic zero.
Multiplying these identities gives $W_\beta=uW_\alpha$ for the full list
of walls with $u$ continuous at one and $u(1)\ne0$. The identity also
holds where some wall vanishes.

## Clearing a graded expression

Write $S_D$ for `space F I ι D`. The spaces increase with $D$ and
$S_D S_E\subseteq S_{D+E}$. For the product, `mul_mem_space` applies
`space_induction` in each argument. On generators the characters multiply
to the character with exponent their sum, and `MvPolynomial.totalDegree_mul`
bounds the degree of the product of the two polynomials in $z$. Both a
character and the constant one belong to $S_0$, so each wall and every
finite product of walls belong to $S_0$.

`IsDenominator T d` means that $d$ is a product of walls for nonzero
characters and $d(b)\ne0$ everywhere on $T$. The empty list gives one,
and `Fin.append` concatenates two lists to represent the product of
their denominators. Repeated characters are allowed.

`Cleared T D f` means that for such a $d$ there is a $p\in S_D$ with
$p(b,z)=d(b)f(b,z)$ for $b$ near one within $T$, simultaneously for all $z$.
If $p=af$ and $q=dg$ are two such identities, their common neighborhood
gives
$$
pq=(ad)fg,\qquad dp+aq=(ad)(f+g).
$$
For the product the bounds add. For the sum any common bound suffices,
since $a,d\in S_0$. Scalar multiplication scales the numerator alone.

Suppose each $y_j$ can be cleared in degree $\delta_j$. Each generator
$p\prod_s y_{j_s}$ in `generated`, with $p\in S_k$, can then be cleared
in degree $k+\sum_s\delta_{j_s}\le D$. The product uses the positions $s$,
so a repeated coordinate contributes each time. `generated.cleared`
extends this to the span by `Submodule.span_induction`, then intersects
the resulting neighborhood with the one on which the given function
agrees with the span element.

## One denominator for the vector

`Triangular.cleared` proceeds by strong induction on the stage $i$.
The earlier stages clear the expression for $W_\beta y_i$ in degree
$\delta_i$. If the resulting numerator is $p=d(W_\beta y_i)$, then the
same $p$ works for $y_i$ with denominator $dW_\beta$. The stage hypotheses
supply the nonzero characters and nonvanishing on $T$.

Applying `generated.cleared` once more gives $p_k=d_k w_k$ in degree $D$
for each output. Set $d=\prod_k d_k$ and $e_k=\prod_{j\ne k}d_j$.
Then $f_k=e_kp_k$ belongs to $S_D$ and satisfies $f_k=d w_k$ by
`Finset.prod_erase_mul`. Finiteness of the output index lets
`Filter.eventually_all` combine the neighborhoods for all components.
Finally `primitiveWalls` factors $d=uW_\alpha$ globally. Nonvanishing
of $d$ on $T$ forces $W_\alpha$ to be nonzero there. This gives the
required single denominator without changing any numerator.
