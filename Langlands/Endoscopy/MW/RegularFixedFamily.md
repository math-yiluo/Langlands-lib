# A torus family in the stabilizer

Work over an algebraically closed field of characteristic zero. Choose a split
pinning of $G$ with torus $T$ and a point $e$ in the chart for $\theta$ such
that $\operatorname{Int}(e)\theta$ preserves the pinning and acts with finite
order on $T$. Let $p$ be a point whose twisted adjoint automorphism preserves
some Borel pair. Suppose its full fixed subgroup is represented by a
commutative group scheme.

`RegularFixedFamilyStatement` says that each point $g$ in this subgroup has
an expression $g=z h(u)$ with $z\in Z(G(k))^\theta$, $u\in T(k)$ and
$h:T\to G$ a morphism of schemes taking $1$ to $1$ and fixed by the twisted
adjoint automorphism at $p$. Thus the second factor lies in a connected family
in the stabilizer, even when the full stabilizer is disconnected.

This gives a family version of the fixed torus inclusion in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.4,
p. 82, used here on the regular locus of I.4.7, p. 85. The torus can be chosen
in pinned coordinates by conjugating the point, and multiplying the translates
of its universal point over a period produces the family.
