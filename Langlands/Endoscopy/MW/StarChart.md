# Normal torus coordinates for the twisted L-group

`Langlands.Endoscopy.MW.StarChartStatement` gives a single choice of
matrix coordinates for the standard dual Levi subgroups of a triplet.
Let $F$ have characteristic zero, let $d$ be Galois pinning data over
its algebraic closure and let $W$ be a topological group with a continuous
homomorphism $\rho$ to the absolute Galois group of $F$. For any
`Triplet d ρ` there exists a `MatrixChart` implementing the pinned Weil
action and dual twist. Its extension is closed in
$\mathrm{GL}_n(\mathbb C)\times W$. Its kernel equals the image of the
complex points of the dual group, is algebraic and stable under conjugate
transpose, and has no nontrivial normal subgroup of unipotent matrices.

Every matrix $t$ in the image of the canonical dual torus is normal.
If an invertible matrix $g$ commutes with $t$, then so does $g^*$.
In particular the commutant in the kernel of any subset of that torus
is stable under conjugate transpose.

This is an auxiliary matrix formulation for the use of torus commutants
in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, proof of (1). The coordinate choice comes from
putting the kernel of `MatrixTripletStatement` in self-adjoint form
and applying `StarTorusStatement` by conjugation inside that kernel.
