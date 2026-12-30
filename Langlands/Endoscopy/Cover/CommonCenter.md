# A quotient map determined by the common dual torus

In §3.2 of arXiv:2209.14357v2, p. 52, Kaletha uses the inclusion of dual
centres in the construction of (3.2.1). `CommonCenterStatement` isolates
the lattice calculation relating that inclusion to the matrix formula of
(3.1.4).

Write $Y$ for the common cocharacter lattice, with actions $\rho$ for the
ambient group and $\rho'$ for the subgroup. The surjective equivariant
maps $g:Y\to M$ and $h:Y\to N$ represent the projections to the two
algebraic fundamental groups. The group `B.group` lies in the ambient
matrix group `L`. The same injective torus map $j$ realizes the centres of
the two ordinary extensions by pullback along $g$ and $h$. The section
$m$ in the subgroup acts on that torus through $\rho'$.

Under these hypotheses $\ker h\subseteq\ker g$ and every
$\rho'(w)y-\rho(w)y$ belongs to $\ker g$. For the exact sequences in
`PinnedLatticeStatement` these are the two range conditions in
`ActionChangeStatement`. There is a unique equivariant $i:N\to M$ with
$i h=g$. It is surjective, its pullback on complex points is a topological
embedding, and the two matrix realizations of each ambient central point
agree after that pullback.

Consequently every topological L-embedding of the original twist that
preserves projection and restricts to the matrix inclusion on the dual
group satisfies `RespectsAmbientCenter`, the compatibility in
`RetwistStatement`. The two centre realizations and the action of $m$ are
inputs. This statement concerns the ordinary extensions and the matrix
embedding into `L` before twisting the target.
