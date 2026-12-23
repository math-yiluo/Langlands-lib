# Comparison on a regular torus

Let $T$ have a basis of cocharacters permuted by $\Gamma$ as the regular set $\Gamma/N$, let $n=[\Gamma:N]$ and write $y$ for the identity basis vector. The lemma `comparison_regular` compares the Kaletha class for $[T[n]\to T]$ represented on the quotient torus by $v=ny-N_{E/F}y$ and the pullback of the Kottwitz class of $y$, both in $H^1(u\to W,T\to T)$. This is the induced torus calculation for Proposition 3.2 of Kaletha, *Rigid inner forms vs isocrystals*.

Restriction to $u$ detects equality here. Indeed, the quotient of two cocycles with equal restrictions defines a class for $T[1]$, and `regular_torus_subsingleton` makes that class trivial. The same cohomology relation witnesses triviality with the subgroup enlarged to $T$.

The lifting condition for the Kaletha family gives a finite-level map for the restriction. Multiplication by $n$ is injective on the lattice, so the cocharacter in the lifting condition must equal $v$. The pushout formula and the Newton condition give the other restriction by evaluating $N_{E/F}y$ on the inverse of the level character. On a delta element for $a\in\mu_n$ the two evaluations coincide since $v(a)=(N_{E/F}y)(a^{-1})$. Equivariance on $u$ and `levelDelta_ext` give equality of the level maps.
