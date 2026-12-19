# Proof of the splitting of a lattice condition along a parabolic decomposition

`leviLattice` proves `LeviLatticeStatement` (module
`Langlands.Endoscopy.Weighted.LeviLattice`): if the range of
$e:\mathfrak l\to\mathfrak g$ is disjoint from $\mathfrak n+\bar{\mathfrak n}$,
$\mathfrak n$ is disjoint from $\bar{\mathfrak n}$, and the additive subgroup
`lat` (written $\mathfrak k$ below) is in good position, then for $z\in\mathfrak l$
and $N\in\mathfrak n$ one has $e(z)+N\in\mathfrak k$ if and only if
$e(z)\in\mathfrak k$ and $N\in\mathfrak k$. This is the lattice step behind
$\mathrm{vol}(\mathfrak k_{SC}\cap\mathfrak u_{Q_L})=1$ in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4,
p. 146; the proof below is a direct argument.

For the forward direction, the good-position hypothesis writes
$e(z)+N=e(w)+b+c$ with $e(w),b,c\in\mathfrak k$, $b\in\mathfrak n$ and
$c\in\bar{\mathfrak n}$. A computation with `abel` gives
$e(z)-e(w)=(b-N)+c$. The left side lies in the range of $e$ (it is
$e(z-w)$), and the right side lies in $\mathfrak n+\bar{\mathfrak n}$
by `Submodule.add_mem_sup`. The first disjointness hypothesis, through
`Submodule.disjoint_def`, makes both zero. Then $b-N=-c$ lies in
$\mathfrak n\cap\bar{\mathfrak n}$, so the second disjointness hypothesis
gives $b-N=0$. Hence $e(z)=e(w)\in\mathfrak k$ and $N=b\in\mathfrak k$.

The reverse direction is `AddSubgroup.add_mem`.
