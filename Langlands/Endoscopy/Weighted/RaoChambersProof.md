# Proof of the chamber path and coarse height statements

`Langlands.Endoscopy.Weighted.Unramified.raoChambers` proves
[`RaoChambersStatement`](RaoChambers.md). It is the pair of
`RaoChambers.chamberPath`, which proves `ChamberPathStatement`, and
`RaoChambers.coarseHeights`, which proves `CoarseHeightsStatement`. The
notation is that of the statement and of the Euclidean root model of
[GMFamilies](../../LinearAlgebra/GMFamilies.md). $Φ$ is a root set in $E$, and
$a$ is a Levi space. A chamber of $a$ is identified with its set of
positive roots $\operatorname{posSet}(Φ,p)$ at a regular point $p\in a$.
For a subspace $b$, $\operatorname{pr}_b$ is the orthogonal projection of
$E$ onto $b$ (`starProjection`), and $\operatorname{res}_b(α)$ is the same
projection of a root $α$, viewed as a vector of $b$ (`restrictedRoot`).
The proof follows the argument sketched on the statement page.

## Chamber paths

`RaoChambers.nilPath` is the path of length zero from a chamber to itself.
`RaoChambers.consPath` prepends a step to a path. Take a chamber $P$
adjacent along $v$ to a chamber $S$, and a path from $S$ to $Q$. Assume
$$
P\setminus S\subseteq P\setminus Q,\quad S\setminus P\subseteq Q\setminus P,
\quad S\setminus Q\subseteq P\setminus Q,\quad Q\setminus S\subseteq Q\setminus P .
$$
Then `consPath` builds a path from $P$ to $Q$. Its chambers and walls are
`Fin.cons P` and `Fin.cons v` of those of the given path. The first two
inclusions are the leaving and entering conditions of the new first step.
The last two let the leaving and entering conditions of the remaining steps,
which are relative to $S$ and $Q$, pass to $P$ and $Q$.

`RaoChambers.exists_chamberPath` fixes $Q=\operatorname{posSet}(Φ,q)$ with
$q$ regular. It proceeds by strong induction on $|P\setminus Q|$. If $P=Q$
the path of length zero is used. Otherwise some simple root $v$ of $P$
satisfies $\langle v,q\rangle<0$. Indeed, if all simple roots of $P$ were
nonnegative at $q$, then `posSet_subset_of_simpleRoots_nonneg` would give
$Q\subseteq P$, and `parabolic_eq_of_subset` would give $Q=P$.
`exists_adjacentAlong` gives a chamber $S=\operatorname{posSet}(Φ,s)$
adjacent to $P=\operatorname{posSet}(Φ,p)$ along $v$.

By `RaoChambers.inner_wall_pos_neg`, $\langle v,p\rangle>0$ and
$\langle v,s\rangle<0$. These follow from `simpleRoot_pos` applied to $v$ in
$P$ and to $-v$ in $S$. Let $α$ be a root in exactly one of $P$ and $S$. By
the definition of adjacency, $\operatorname{res}_a(α)=t\,v$ for some real
$t$, so $\langle α,x\rangle=t\langle v,x\rangle$ for $x\in a$
(`RaoChambers.inner_eq_mul_of_restrictedRoot_eq`). If $α\in P\setminus S$
then $t>0$, so $\langle α,q\rangle<0$ and $α\notin Q$. If $α\in S\setminus P$
then $t<0$, so $\langle α,q\rangle>0$ and $α\in Q$. These two facts are
`RaoChambers.step_signs`, and they give the four inclusions above. Next,
choose a root $α_0\in P$ with $\operatorname{res}_a(α_0)=v$, using
`exists_root_of_mem_simpleRoots`. Then $\langle α_0,s\rangle=\langle v,s\rangle<0$,
so $α_0\in P\setminus Q$ and $α_0\notin S\setminus Q$. Together with
$S\setminus Q\subseteq P\setminus Q$, this gives $|S\setminus Q|<|P\setminus Q|$.
The induction hypothesis then provides a path from $S$ to $Q$, and
`consPath` prepends the step from $P$ to $S$.

## Projection along a path

`RaoChambers.exists_starProjection_sub_eq_smul` is the telescoping step. Let
$L\le a$ and let $H$ be a family on the chambers of $a$ with $-H$ positive
orthogonal. Take a chamber path from $P$ to $P'$ and a vector $u\in E$.
Assume every root $α\in P\setminus P'$ satisfies
$\operatorname{pr}_L(α)=s\,u$ for some $s\ge 0$. Then
$$
\operatorname{pr}_L H(P')-\operatorname{pr}_L H(P)=r\,u
$$
for some $r\ge 0$. The proof is by `Fin.induction` along the path. At step
$i$ the chambers $c_i$ and $c_{i+1}$ are adjacent along the wall $w_i$.
Positive orthogonality of $-H$ gives $H(c_{i+1})=H(c_i)+r_i w_i$ with
$r_i\ge 0$. Choose a root $α\in c_i$ with $\operatorname{res}_a(α)=w_i$.
`simpleRoot_pos` applied to $-w_i$ in $c_{i+1}$ shows $α\notin c_{i+1}$.
Hence $α$ leaves at this step, and the leaving condition of the path puts
it in $P\setminus P'$. By `restrictedRoot_nested`,
$\operatorname{pr}_L(w_i)=\operatorname{pr}_L(α)$, which is a nonnegative
multiple of $u$ by assumption. So each step adds a nonnegative multiple of
$u$.

The assumption is checked through `RaoChambers.inner_signs_of_mem_sdiff`.
Let $P$ be a chamber of $a$, and let $x,x'$ be points with
$\operatorname{posSet}(Φ,x)\subseteq P$ and
$\operatorname{posSet}(Φ,x')\subseteq P'$. Then every
$α\in P\setminus P'$ satisfies $\langle α,x\rangle\ge 0$ and
$\langle α,x'\rangle\le 0$. If $\langle α,x\rangle<0$, then $-α$ would lie in
$P$ together with $α$. If $\langle α,x'\rangle>0$, then $α$ would lie in
$P'$.

## Coarse heights

Let $L$ be in `leviSpaces Φ a`. Then $L\le a$, because $L$ is a face
space `faceSpace Φ a F`, the intersection of $a$ with root hyperplanes.
For a finite set $C$, `RaoChambers.projectedHeight` is the
projection to $L$ of $H(P)$, where $P$ is a chosen chamber of $a$ with
$C\subseteq P$. It is $0$ when no such chamber exists. Every chamber of $L$
has such a refinement by `exists_fine_parabolic_extension`.

*Refinements of one chamber.* `RaoChambers.starProjection_heights_eq`
treats a regular point $x$ of $L$ and chambers $P,P'$ of $a$ containing
$C=\operatorname{posSet}(Φ,x)$. It shows that $H(P)$ and $H(P')$ have the
same projection to $L$. Apply the telescoping step to a path from $P$ to
$P'$, with $u=0$. For $α\in P\setminus P'$ the sign lemma with $x=x'$ gives
$\langle α,x\rangle=0$. Regularity of $x$ in $L$ then forces
$\operatorname{res}_L(α)=0$. Apply this to the chosen refinement of $C$ and
to any chamber $S$ of $a$ containing $C$. This proves
`HeightsUnder Φ Φ L a T H` for $T=$ `projectedHeight Φ a L H`.

*Adjacent chambers.* `RaoChambers.starProjection_mem_ray` treats chambers
$C=\operatorname{posSet}(Φ,x)$ and $C'=\operatorname{posSet}(Φ,x')$ of $L$
that are adjacent along $u$, refined by $P$ and $P'$. It shows that every
$α\in P\setminus P'$ has $\operatorname{pr}_L(α)$ a nonnegative multiple of
$u$. Suppose first that $\operatorname{res}_L(α)=t\,u$. Then
$\langle α,x\rangle=t\langle u,x\rangle\ge 0$ with $\langle u,x\rangle>0$,
so $t\ge 0$. Otherwise $\operatorname{res}_L(α)\neq 0$, so $α$ pairs nonzero
with $x$ and $x'$. The sign lemma then gives $\langle α,x\rangle>0$ and
$\langle α,x'\rangle<0$, so $α\in C\setminus C'$. This contradicts the
adjacency condition for roots whose restriction is not a multiple of $u$.
The telescoping step, applied to a path from the chosen refinement of $C$
to that of $C'$, gives $T(C')-T(C)=r\,u$ with $r\ge 0$. In other words
$(-T)(C)-(-T)(C')=r\,u$, so $-T$ is a positive orthogonal set on $L$.
