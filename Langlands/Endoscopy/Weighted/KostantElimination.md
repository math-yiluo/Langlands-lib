# Height elimination in the two unipotent subgroups

This is the construction of both conjugations in `KostantBigCellStatement`.
The negative step solves the regular toral orbit problem of Kottwitz §4.2.
The positive step uses `Ngo.principalBorelDecomposition` for the slice
translated by the lowering vector, in the conventions of `KostantBigCell`.
Write $H$ for the regular toral vector, $f$ for `principalMinus p`, and
$\mathfrak g_i$ for `principalGrade p i`.

## Finite induction

For $s=\pm1$, write $V_d=\sum_{i>d}\mathfrak g_{si}$ for `higher p s d`.
We work on $X+V_d$ with a subgroup $U$ and allow a final error in a
submodule $C$. At step $n>0$ the current perturbation $y$ differs from
the target perturbation by an element of $V_{d+n-1}+C$. Split this
difference as $e+w$ with
$$
 e\in\mathfrak g_{s(d+n)},\qquad w\in W=V_{d+n}+C.
$$
`Corrects` requires one $g\in U$ working for every $y\in V_d$. Its action
sends $X+y$ to $X+z$ with $z\in V_d$ and $z-y+e\in W$. The new difference
from the target lies in $W$. Such corrections add by composing group
elements. An error in $W$ needs only the identity. For $W\subseteq V_d$
and $e\in V_d$, `correct_of_action` suffices when
$$
 \operatorname{Ad}(g)X-X+e\in W,\qquad
 (\operatorname{Ad}(g)-1)V_d\subseteq W .
$$
`eliminate` repeats this step until $V_{d+n}=0$, using the Coxeter bound
on the absolute degrees of nonzero grades.

To verify the estimates, `grade_eq` expresses $\mathfrak g_i$ as the sum
of torus weight spaces with pairing $i$ times `p.positiveScale` against
the positive cocharacter. Suppose $\alpha$ has degree $sn$. A shift from
$\beta$ to $\beta+(m+r)\alpha$ takes oriented degree $i$ to
$i+(m+r)n$. This gives `shift` by linearity for $m\ge0$. In particular
`raise` applies with $r=1$ to send $V_d$ into $V_{d+n}$ under
$\operatorname{Ad}(g)-1$.

## The negative conjugation

`negative` takes $s=-1$, $d=0$, $X=H$, $C=0$, with perturbation initially
zero and target $f\in\mathfrak g_{-1}$. For $e$ in a root space of degree
$-n$, regularity gives the nonzero differential needed by
`KostantRootAction.rootTranslation` to send $H$ to $H-e$. The root
subgroup belongs to $U^-$ by positivity against the opposite cocharacter.
The triangular bound on the action gives `raise` on the negative part.
Induction over the sum of the root spaces supplies the whole correction.

## The positive conjugation

`positive` takes $s=1$, $d=-1$, $X=f$, with initial perturbation
$H\in\mathfrak g_0$ and target zero. Here $C$ is the Lie centralizer of
`principalPlus p`. In good characteristic `principalBorelDecomposition`
places $C$ in $V_{-1}$ and writes any $e\in\mathfrak g_{n-1}$ as
$[f,x]+c$ with $x\in\mathfrak g_n$ and $c\in C\cap\mathfrak g_{n-1}$.
Retain $c$ and split $x$ into root vectors. For each such vector $w$,
`KostantRootAction.firstOrder` gives a point of the corresponding positive
root subgroup with
$$
 \operatorname{Ad}(g)f-f=[w,f]\pmod {V_{n-1}}.
$$
Indeed `shift` places the remainder in degrees at least $-1+2n>n-1$.
The displayed bracket cancels $[f,w]$, and `raise` controls the change
on $V_{-1}$. The finite induction therefore lands in $f+C$.
