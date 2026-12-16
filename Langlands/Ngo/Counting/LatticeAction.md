# Descending the action and the twisted groupoid

The quotient comparison in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§8.1.9–13, pp. 138–140 is expressed here at the level of twisted
geometric points. The module states the comparison and gives no proof.

Let a locally finite type commutative group $G$ act on a locally finite
type scheme $X$ over a finite field, with quasi-compact geometric stabilizers.
Let $q:G\to Q$ and $\pi:X\to Y$ represent the fppf quotients by the same
étale torsion-free subgroup $L$, with $Q$ a locally finite type commutative
group. `IsActionMap` expresses equivariance of $\pi$ over $q$ on every scheme
test. `LatticeActionStatement` asserts existence and uniqueness of an action
of $Q$ on $Y$ satisfying that equation.

The statement gives an equivalence of twisted groupoids sending $(m,p)$ to
$(\pi(m),q(p))$ and an arrow labelled $h$ to one labelled $q(h)$. If the
target is finite in the groupoid sense, so is the source. Every invariant
weight over a characteristic zero field has the same weighted sum on the
target as its pullback on the source, including the automorphism denominators.

The action descends because $\pi(gx)$ is unchanged upon translating either
input by $L$. The action identities can be checked on local lifts. On
geometric points the kernel of $q$ acts simply transitively on each fibre
of $\pi$, as in `LatticeGroupStatement` and `LatticeOrbitStatement`. These
are the fibre conditions of `FreeQuotientStatement`. Transport of arbitrary
weights uses invariance of weighted cardinality under equivalence.
