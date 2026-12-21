# Constructing the chamber functions

`Langlands.Stabilization.Local.Chamber.chamberCutoff` proves the full
[`ChamberCutoffStatement`](ChamberCutoff.md). Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.1.1,
printed pp. 935–936 (PDF pp. 375–376), give conditions (1)–(5) and the
averaging and transport formulas. The source is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

The proof works in affine coordinates on the height space. Write $C_P$
for the open cone defined by $\langle r,x\rangle>0$ for all $r\in P$.
The finite set $P$ consists of the roots positive at a regular point of
the subspace $a$. Roots vanishing identically on $a$ never enter $P$.

## Equal weights on walls and support

The source asserts existence. The explicit choice `equalShare` divides
one equally among the chambers incident at $x$, meaning those for which
$\langle r,x\rangle\ge 0$ for every $r\in P$. To see why there is at
least one, `incident_nonempty` chooses a regular direction $y$ by
`GMFamily.exists_isRegular`. By `GMFamily.exists_pos_perturb`, some
$t>0$ preserves every strict sign at $x$ when passing to $x+ty$. A root
form nonzero on $a$ that vanishes at $x$ takes the nonzero value
$t\langle r,y\rangle$ there. Thus $x+ty$ is regular, and any root positive
at this point was nonnegative at $x$.

If $k$ chambers are incident, the $k$ weights of $1/k$ and the remaining
zeros all lie in $[0,1]$ and sum to one, even at the common vertex.
Choose $z\in C_P$ using the regular point defining $P$. For every $x$
incident to $P$, $x+z\in C_P$. This proves (1) with vertex $-z$ and
completes (2) for `equalShare`.

For any `IsPartition` let $y_P$ be the vertex in (1). Each closed
half-space $\langle r,x-y_P\rangle\ge 0$ for $r\in P$ contains the
nonzero locus of $\omega_P$, hence also its closure `tsupport`.
Replacing $y_P$ by $y_P-z$ makes all these inequalities strict on that
closure. This argument needs no continuity of the weights.

## Where a weight equals one

For a finite family of points $y_i$, `dominates` finds $v$ with
$v-y_i\in C_P$ for every $i$. It takes $v=tz$ with $z\in C_P$ and
imposes the finitely many bounds
$$
t>\frac{\langle r,y_i\rangle}{\langle r,z\rangle}\qquad(r\in P).
$$
Apply this to all support vertices $y_Q$. For $Q\ne P$, the two positive
sets differ on a root whose restriction to $a$ is nonzero. By regularity
its signs are opposite. Closure of $R$ under negation lets `opp_root`
orient it as $r\in P$ and $-r\in Q$. For $x\in v+C_P$ one has
$\langle r,x\rangle>\langle r,v\rangle>\langle r,y_Q\rangle$,
whereas $\omega_Q(x)\ne 0$ would force $\langle r,x-y_Q\rangle<0$.
Thus only $\omega_P$ can contribute to (2), proving (3). This also covers
the case of just one chamber.

## Averaging, transport and Levi restriction

Applying `dominates` to $-y_i$ and negating the result gives a vertex
$u$ with $y_i+C_P\subseteq u+C_P$ for every $i$. This is `lower_vertex`.
It supplies the uniform support bound in both finite sums below.

For (4) on a fixed representative, `averaged` takes the mean of
$\omega_{wP}(wx)$ over a finite group $W$. Preservation of positivity of
differences puts each summand's nonzero locus in $w^{-1}y_{wP}+C_P$.
The sum over chambers of the mean is one by reindexing $P\mapsto wP$
and cancelling $|W|$. Right multiplication permutes $W$, giving
equivariance of the mean.

For identifications $e$ of chambers and $t$ of points preserving
positivity of differences, `transported` assigns to $Q$ at $y$ the
value $\omega_{e^{-1}Q}(t^{-1}y)$. The bounds are inherited, the support
vertex becomes $t(y_{e^{-1}Q})$, and reindexing by $e^{-1}$ preserves the
sum. Evaluation at $(eP,tx)$ recovers $\omega_P(x)$ as in (4).
Equivariance gives independence when both inverse identifications change
by the action of the same element of $W$.

For (5), restriction to $S\subseteq R$ models intersection with the
smaller ambient Levi space. The weight at $Q$ sums the weights with
$P\cap S=Q$. Each such $P$ contains $Q$, so $C_P\subseteq C_Q$.
`restricted` applies `lower_vertex` to the vertices $y_P$ using $C_Q$.
Interchanging the sums counts each $P$ once. In both restriction and
averaging, nonnegativity and total mass one imply the upper bound one.
If intersection intertwines the actions, reindexing by $P\mapsto wP$
proves equivariance of the restricted weights. The group actions, the
identifications and their compatibilities are inputs to this combinatorial
argument.
