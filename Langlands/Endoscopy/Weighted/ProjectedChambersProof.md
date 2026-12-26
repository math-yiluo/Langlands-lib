# Proof of the projection of centralizer heights to a finer arrangement

`Langlands.Endoscopy.Weighted.ChamberWeight.projectedChambers` proves
[`ProjectedChambersStatement`](ProjectedChambers.md). It uses two results
from other modules. The first is the chamber path statement
`ChamberPathStatement`, the first component of
[`raoChambers`](RaoChambersProof.md). The second is the face value
statement `FaceValuesStatement`, the first component of
[`faceExpansion`](FaceExpansionProof.md). The helper lemmas are in the
namespace `ChamberWeight.ProjectedChambers`.

The notation is that of the statement page and of the Euclidean root model
of [GMFamilies](../../LinearAlgebra/GMFamilies.md). $R'$ and $R$ are root
sets in $E$. $b$ is a Levi space for $R'$, $a$ is a Levi space for $R$, and
$b\le a$. For a subspace $c$, $\operatorname{pr}_c$ is the orthogonal
projection of $E$ onto $c$ (`starProjection`). $\operatorname{res}_c(α)$ is
the projection of a root $α$, viewed as a vector of $c$ (`restrictedRoot`).
$\operatorname{pos}_R(x)$ is the set of roots of $R$ positive at $x$
(`posSet`). A chamber of $R'$ on $b$ is $\operatorname{pos}_{R'}(x)$ for a
regular point $x$ of $b$. The alignment hypothesis says: every $α\in R$ with
$\operatorname{res}_b(α)\ne 0$ has $\operatorname{res}_b(α)=r\,\operatorname{res}_b(β)$
for some $β\in R'$ and $r\in\mathbb R$. Finally, $-H$ is a positive orthogonal
set for $R$ on $a$. For chambers $S,S'$ of $a$ adjacent along $w$, this means
$(-H)(S)-(-H)(S')=c\,w$ with $c\ge 0$.

## Oriented restrictions

`exists_aligned_root`. Let $α\in R$ with $\operatorname{res}_b(α)\ne 0$.
Then $\operatorname{res}_b(α)=r\,\operatorname{res}_b(β)$ with $β\in R'$
and $r>0$. Moreover, for every $x\in b$, $α\in\operatorname{pos}_R(x)$ if
and only if $β\in\operatorname{pos}_{R'}(x)$. The alignment hypothesis gives
such a $β$ with some real $r$. Here $r\ne 0$ because the restriction of
$α$ is nonzero. If $r<0$, replace $β$ by $-β\in R'$ and $r$ by $-r$. For
$x\in b$ we have $\langle α,x\rangle=r\langle β,x\rangle$, which gives the
sign statement.

`exists_nonneg_smul_wall_of_mem_sdiff`. Let $P$ and $Q$ be chambers of $R'$
on $b$, with $P$ adjacent to $Q$ along $v$. Every $β\in P\setminus Q$ has
$\operatorname{res}_b(β)=t\,v$ with $t\ge 0$. A multiple exists by the
adjacency condition: roots whose restriction is not a multiple of $v$ lie
in both chambers or in neither. Write $P=\operatorname{pos}_{R'}(x)$ with
$x$ regular. Then $\langle v,x\rangle>0$ by `simpleRoot_pos`, and
$0<\langle β,x\rangle=t\langle v,x\rangle$. So $t>0$.

## Chamber lifts and projected jumps

`exists_nonneg_smul_of_mem_sdiff`. Let $x,y$ be regular points of $b$ for
$R'$, let $S$ be a chamber of $R$ on $a$ with
$\operatorname{pos}_R(x)\subseteq S$, and let $S'$ be a set with
$\operatorname{pos}_R(y)\subseteq S'$. Let $v\in b$, and assume that every
$β\in\operatorname{pos}_{R'}(x)\setminus\operatorname{pos}_{R'}(y)$ has
$\operatorname{res}_b(β)$ a nonnegative multiple of $v$. Then every
$α\in S\setminus S'$ has $\operatorname{res}_b(α)$ a nonnegative multiple
of $v$. If $\operatorname{res}_b(α)=0$, take the multiple $0$. Otherwise
take $β$ and $r>0$ from `exists_aligned_root`. Then
$\langle α,x\rangle=r\langle β,x\rangle\ne 0$, since $x$ is regular and
$\operatorname{res}_b(β)\ne 0$. If $\langle α,x\rangle<0$, then
$-α\in\operatorname{pos}_R(x)\subseteq S$. This is impossible, since $α\in S$
and $S$ is the set of roots positive at a point. Hence
$α\in\operatorname{pos}_R(x)$, so $β\in\operatorname{pos}_{R'}(x)$. If
$β\in\operatorname{pos}_{R'}(y)$, then $α\in\operatorname{pos}_R(y)\subseteq S'$,
which is false. So $β$ lies in the difference, and
$\operatorname{res}_b(α)=r\,\operatorname{res}_b(β)$ is a nonnegative
multiple of $v$.

`exists_nonneg_smul_heights_sub`. Under the same hypotheses, now with $S'$
a chamber of $R$ on $a$, there is $t\ge 0$ such that
$$
-\operatorname{res}_b H(S)-\bigl(-\operatorname{res}_b H(S')\bigr)=t\,v .
$$
`ChamberPathStatement` gives a path of chambers $c_0=S,\dots,c_n=S'$ of $R$
on $a$. The chambers $c_i$ and $c_{i+1}$ are adjacent along a wall $w_i$, and
the roots leaving at each step lie in $S\setminus S'$. Choose $α\in c_i$
with $\operatorname{res}_a(α)=w_i$ (`exists_root_of_mem_simpleRoots`).
Since $-w_i$ is simple in $c_{i+1}$, `simpleRoot_pos` shows that $α$ is
negative at a regular point of $c_{i+1}$. So $α\notin c_{i+1}$, hence
$α\in S\setminus S'$. By the previous lemma,
$\operatorname{res}_b(α)=r\,v$ with $r\ge 0$. Positive orthogonality of
$-H$ gives $(-H)(c_i)-(-H)(c_{i+1})=c\,w_i$ with $c\ge 0$. Since $b\le a$,
projecting to $b$ sends $w_i=\operatorname{res}_a(α)$ to
$\operatorname{res}_b(α)$ (`Submodule.orthogonalProjectionOnto_starProjection_of_le`).
So the projected jump at step $i$ is $c\,r\,v$. The sum over the steps
telescopes (`Fin.sum_univ_castSucc`, `Fin.sum_univ_succ`) to the stated
difference, with $t$ the sum of the $c\,r$.

## Construction of $T$

For each chamber $P$ of $R'$ on $b$, choose a regular point $x_P$ with
$P=\operatorname{pos}_{R'}(x_P)$. Then choose a chamber $S_P$ of $R$ on $a$
with $\operatorname{pos}_R(x_P)\subseteq S_P$ (`exists_parabolic_posSet_subset`,
using $x_P\in b\le a$). Put $T(P)=\operatorname{res}_b H(S_P)$ for a chamber
$P$, and $T(P)=0$ for any other finite set.

*Positive orthogonality.* Let $P$ and $Q$ be chambers adjacent along $v$.
By `exists_nonneg_smul_wall_of_mem_sdiff`, every root of $P\setminus Q$
restricts to a nonnegative multiple of $v$. This is the hypothesis of
`exists_nonneg_smul_heights_sub` for $x=x_P$, $y=x_Q$, $S=S_P$ and
$S'=S_Q$. Hence $(-T)(P)-(-T)(Q)=t\,v$ with $t\ge 0$.

*`HeightsUnder`.* Let $y$ be regular for $R'$ on $b$, and let $U$ be a
chamber of $R$ on $a$ with $\operatorname{pos}_R(y)\subseteq U$. Put
$P=\operatorname{pos}_{R'}(y)$. Apply `exists_nonneg_smul_heights_sub` with
$x=x_P$, $S=S_P$, $S'=U$ and $v=0$. Its hypothesis holds trivially, since
$\operatorname{pos}_{R'}(x_P)=P=\operatorname{pos}_{R'}(y)$. The conclusion
$\operatorname{res}_b H(S_P)=\operatorname{res}_b H(U)$ says
$T(P)=\operatorname{pr}_b H(U)$.

## The face formula

Let $D$ be a `FaceSections R' R b a`, let $Q$ be a face of $R'$ on $b$, and
let $P\supseteq Q$ be a chamber of $R'$ on $b$. Let $U$ be a chamber of $R$
on $a$ containing $F=\operatorname{pos}_R(z)$, where $z=D.x(Q)$. By
`D.represents`, $z\in b$ and $\operatorname{pos}_{R'}(z)=Q$. Write
$P=\operatorname{pos}_{R'}(y)$ with $y$ regular.

First, $F\subseteq\operatorname{pos}_R(y)$. Let $α\in F$. Then
$\operatorname{res}_b(α)\ne 0$, since $z\in b$ and $\langle α,z\rangle>0$.
Let $β$ be as in `exists_aligned_root`. Then
$β\in\operatorname{pos}_{R'}(z)=Q\subseteq P=\operatorname{pos}_{R'}(y)$,
so $α\in\operatorname{pos}_R(y)$.

Choose a chamber $V$ of $R$ on $a$ with $\operatorname{pos}_R(y)\subseteq V$.
The family $H=H-0$ is a signed height, since $-0$ is trivially positive
orthogonal. So `FaceValuesStatement` gives values $k$ with
$k(F')=\operatorname{pr}_{a_{F'}}H(S)$ for every face $F'$ of $R$ on $a$ and
every chamber $S\supseteq F'$. Here $a_{F'}$ is `faceSpace R a F'`. The set
$F$ is such a face because $z\in a$. Both $V$ and $U$ contain $F$, so
$\operatorname{pr}_{a_F}H(V)=\operatorname{pr}_{a_F}H(U)$.

By `faceSpace_eq_centralSpace` on both sides and `D.centers`, the face space
$b_Q$ of $Q$ satisfies $b_Q\le a_F$. Also $b_Q\le b$. For subspaces
$V_1\le V_2$, $\operatorname{pr}_{V_1}\operatorname{pr}_{V_2}=\operatorname{pr}_{V_1}$
(`starProjection_starProjection`). Using `HeightsUnder` at $y$ and $V$,
$$
\operatorname{pr}_{b_Q}T(P)=\operatorname{pr}_{b_Q}\operatorname{pr}_bH(V)
=\operatorname{pr}_{b_Q}\operatorname{pr}_{a_F}H(V)
=\operatorname{pr}_{b_Q}\operatorname{pr}_{a_F}H(U)
=\operatorname{pr}_{b_Q}H(U).
$$
This is the face formula of the statement.
