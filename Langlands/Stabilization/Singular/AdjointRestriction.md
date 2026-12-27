# The adjoint character on the auxiliary torus orbit

`AdjointRestrictionStatement` is a reduction for the proof of Proposition 7.5 in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), pp. 387–389. It computes the character on geometric lifts of rational adjoint elements using a maximal torus of the connected reductive stabilizer. This allows the torus calculations for `LieOrbitFactor` to apply to a singular orbit.

Let $F$ be a nonarchimedean local field of characteristic zero, $K$ a separable closure of $F$ and $\Gamma=\operatorname{Gal}(K/F)$ with its Krull topology. Let $I$ be a connected reductive $F$-group and $T$ an elliptic maximal $F$-torus of $I$.

Let $\Gamma$ act by automorphisms on a group $S$, with each map $\sigma\mapsto\sigma(g)$ locally constant. Suppose $\Gamma$ and $S$ act on a set $V$ with $\sigma(g\cdot v)=\sigma(g)\cdot\sigma(v)$. Fix $x\in V^\Gamma$ on which the centre of $S$ acts trivially, and a $\Gamma$-equivariant isomorphism from its stabilizer in $S$ to $I(K)$. Using the inverse isomorphism gives an inclusion $j$ of $T(K)$ in $S$.

The statement constructs the auxiliary orbit by taking the $\Gamma$-fixed subset $j(T(K))$ as base point for left translation on subsets of $S$. This action is compatible with the pointwise Galois action on subsets. Its stabilizer contains the centre and identifies with $T(K)$ through the inverse of $j$ on its image.

For a fixed dual centre element of $I$, the auxiliary factor uses its restriction to $T$ in the descended Tate pairing. On every adjoint lift, the adjoint character of this factor equals the singular weight of the class obtained by translating $x$ by the lift. The equality concerns relative characters and requires no choice of an absolute transfer normalization. The argument in terms of a coset orbit is a derived construction for comparing these pairings.
