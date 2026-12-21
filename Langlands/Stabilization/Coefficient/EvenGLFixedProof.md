# Connectedness and the scalar centralizer of the pinned symplectic group

The theorem `evenGLFixed` proves
[`EvenGLFixedStatement`](EvenGLFixed.md). Let $J$ be the signed antidiagonal
matrix `signedAntidiagonal n ℂ`, with $J_{k,n-1-k}=(-1)^k$, which is
$\widetilde J$ of Arthur (1.2.1), and let
$\theta(g)=J\,{}^tg^{-1}J^{-1}$ be the pinned involution `twist n ℂ`. For
every positive even $n$ the theorem proves four facts:

1. $GL_n(\mathbb C)$ is connected (`connectedSpace_GL`, for an arbitrary
   finite index type);
2. $\theta(g)=g$ exactly when $gJ\,{}^tg=J$, that is, when $g$ lies in
   `pinnedSymplectic n` (`twist_eq_self_iff_mem_pinnedSymplectic`, for every
   $n$);
3. `pinnedSymplectic n` is connected (`isConnected_pinnedSymplectic`);
4. an element of $GL_n(\mathbb C)$ commutes with every element of
   `pinnedSymplectic n` exactly when it is a scalar matrix $z\cdot 1$ with
   $z\in\mathbb C^\times$ (`mem_centralizer_pinnedSymplectic_iff`).

These are the standard facts about the symplectic group $Sp_n(\mathbb C)$,
written in the basis of the pinned involution. The proofs use the Library's
Darboux normal form and big-cell decomposition in
[`Darboux`](../../GroupScheme/SymplecticMatrix/Darboux.md) and
[`Generation`](../../GroupScheme/SymplecticMatrix/Generation.md), together
with Mathlib.

## Continuity into $GL$

The topology of $GL_l(\mathbb C)$ is the topology of units, so a map into it
is continuous when both the matrix and its inverse depend continuously on the
point. `continuous_GL_of_continuous_val` shows that the first condition is
enough. The inverse is the matrix inverse (`GeneralLinearGroup.coe_inv`), and
Mathlib's `continuousAt_matrix_inv` makes it continuous at every matrix whose
determinant is a point of continuity of `Ring.inverse`. Over $\mathbb C$ this
is inversion, which is continuous at the nonzero determinant of a unit.

## Connectedness of $GL_l(\mathbb C)$

Let $g$ be invertible and put $A=g-1$. The polynomial
$p(T)=\det(1+T\,A)\in\mathbb C[T]$ evaluates to $\det(1+tA)$ at every $t$
(this follows from `RingHom.map_det` applied to evaluation at $t$). Since
$p(0)=1$, $p\neq0$, so $p$ has finitely many roots
(`Polynomial.finite_setOfPred_isRoot`). The complement $S$ of a countable
subset of $\mathbb C$, a real vector space of dimension $2$, is connected
(`Set.Countable.isConnected_compl_of_one_lt_rank`). The map
$S\to GL_l(\mathbb C)$, $t\mapsto 1+tA$, is continuous by the previous
section, so its range is connected. This range contains $1$ (at $t=0$) and
$g$ (at $t=1$). Hence $g$ lies in the connected component of $1$ for every
$g$, and `connectedSpace_iff_connectedComponent` gives connectedness.

## The fixed points of $\theta$

Write $T(g)$ for `transposeInv n ℂ g`. The inverse of $T(g)$ has
underlying matrix ${}^tg$ by definition. In the group,
$J\,T(g)\,J^{-1}=g$ is equivalent to $J\,T(g)=gJ$ and then to
$gJ\,T(g)^{-1}=J$. Comparing underlying matrices turns the last equation into
$gJ\,{}^tg=J$.

## Properties of $J$ for even $n$

For even $n$, the matrix $J$ is antisymmetric
(`signedAntidiagonal_transpose_eq_neg`): the entries at $(k,n-1-k)$ and
$(n-1-k,k)$ are $(-1)^k$ and $(-1)^{n-1-k}$, and $k$ and $n-1-k$ have
different parities. Its diagonal is zero (`signedAntidiagonal_apply_self`),
because $k=n-1-k$ would make $n$ odd. It is invertible
(`det_signedAntidiagonal_ne_zero`) since `signedAntidiagonalUnit` is a unit
with underlying matrix $J$. Taking determinants in $hJ\,{}^th=J$ shows that
every such $h$ is invertible (`det_ne_zero_of_mul_mul_transpose`).

## Transport by a Darboux basis

By `exists_mul_mul_transpose_eq_J` there are $k$, a matrix $P$ of size
$(k+k)\times n$ and a two-sided inverse $P'$ with
$PJ\,{}^tP=J_{\mathrm{std}}$, the standard alternating matrix of Mathlib's
`symplecticGroup`. By `mul_mul_mem_symplecticGroup_iff`, $PhP'$ is
standard symplectic exactly when $hJ\,{}^th=J$. Since
$P(P'MP)P'=M$, `pinned_of_mem_symplecticGroup` deduces that $P'MP$
preserves $J$ for every standard symplectic $M$.

## Connectedness of the fixed group

Consider the continuous map
\[
 (X,Z,A,Y)\longmapsto
 \mathrm{upper}(X+{}^tX)\,\mathrm{lower}(Z+{}^tZ)\,\mathrm{levi}(A)\,
 \mathrm{upper}(Y+{}^tY)
\]
from $M_k(\mathbb C)\times M_k(\mathbb C)\times GL_k(\mathbb C)\times
M_k(\mathbb C)$ to matrices. Its values are standard symplectic
(`upper_mem`, `lower_mem` and `levi_mem`, since $X+{}^tX$ is symmetric).
Composing with $M\mapsto P'MP$ gives a map $\psi$ into $GL_n(\mathbb C)$ with
values in `pinnedSymplectic n`. Its entries are polynomial in the entries
of $X,Z,Y$, of $A$ and of $A^{-1}$, so $\psi$ is continuous. Conversely, let
$g$ preserve $J$. Then $PgP'$ is standard symplectic, and
`exists_eq_upper_mul_lower_mul_levi_mul_upper` writes it as
$\mathrm{upper}(X)\,\mathrm{lower}(Z)\,\mathrm{levi}(A)\,\mathrm{upper}(Y)$
with $X,Z,Y$ symmetric. Since $\tfrac12 S+{}^t(\tfrac12 S)=S$ for symmetric
$S$, $\psi(\tfrac12X,\tfrac12Z,A,\tfrac12Y)=P'(PgP')P=g$. Thus the range of
$\psi$ is `pinnedSymplectic n`. The domain is connected: the matrix factors
are products of copies of $\mathbb C$, and $GL_k(\mathbb C)$ is connected by
`connectedSpace_GL`. So the range is connected.

## The centralizer

Scalar matrices commute with every matrix (`Matrix.scalar_commute`), which
gives one direction. For the other, let $g$ commute with `pinnedSymplectic n`.
Since $n>0$, the endomorphism $v\mapsto gv$ of $\mathbb C^n$ has an
eigenvalue $\mu$ (`Module.End.exists_eigenvalue`). Let $E$ be its
eigenspace. If $h$ preserves $J$ and $v\in E$, then
$g(hv)=h(gv)=\mu\,hv$, so $E$ is stable under `pinnedSymplectic n`. Its image
$W=P(E)$ is then stable under every standard symplectic $M$, because
$MPv=P(P'MP)v$ and $P'MP$ lies in `pinnedSymplectic n`. Also $W\neq0$,
because $P'P=1$ makes $P$ injective and $E\neq0$.
`eq_top_of_forall_mulVec_mem` (irreducibility of the standard representation
by symplectic transvections) gives $W=\mathbb C^{k+k}$. For any $v$, $Pv=Pe$
with $e\in E$, and applying $P'$ gives $v=e\in E$. Hence $gv=\mu v$ for all
$v$, and evaluating at the standard basis vectors gives $g=\mu\cdot 1$. Since
$g$ is a unit of the nonzero ring $M_n(\mathbb C)$, $\mu\neq0$, and
$g$ is the scalar matrix of $z=\mu\in\mathbb C^\times$.

## Source

The statement and its source are described on the page of
[`EvenGLFixedStatement`](EvenGLFixed.md): Arthur, *The Endoscopic
Classification of Representations*, §1.2, (1.2.1), printed p. 9
(`arthur-2013-endoscopic-classification`). The proof above does not follow
any printed argument. It uses the Library's Darboux and big-cell results
together with Mathlib.
