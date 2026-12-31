# Transporting additivity to Galois lattices

Fix a finite Galois extension $L/F$ with group $G$. For a commutative group
scheme $T$ over $F$, write `Ch L T` for the characters of $T_L$.
`OnTori` is the short exact sequence hypothesis of
`TorusAdditiveInvariantStatement`. This module derives its consequence for an
exact pair of integral $G$-lattice maps with finite final cokernel.

A `Model` for $A$ consists of a commutative group scheme $T$ split as a torus
over $L$ and an equivariant identification $A\simeq X^*(T_L)$.
`realize` chooses such a model for every lattice by
`torusGaloisLatticeRealization`. Conversely a model implies that $A$ is finite
free over $\mathbb Z$, by the character computation for a split torus.

Given models $X,Y,Z$ for a short exact sequence of lattices
$A\xrightarrow{i}B\xrightarrow{p}C$, `Model.transport` conjugates the maps
by these identifications. The resulting character maps are equivariant, so
`IsSplitTorus.existsUnique_hom_of_equivariant_characterMap` gives maps of
tori in the reverse direction. Over $L$ each model has the diagonalizable
presentation given by its own character lattice. Thus
`multiplicativeTypeGaloisExactness` converts exactness into a closed subgroup
and the fppf quotient by its range. Applying the hypothesis and exchanging
the summands proves `OnTori.exact`,

$$
w(Y.T)=w(X.T)+w(Z.T).
$$

`OnTori.unique` uses the identity on $A$ followed by the map to zero. Fix the
middle and last models and vary the first. Cancellation shows that all models
of $A$ have the same value. This justifies `latticeValue`, defined by a chosen
model on lattices and zero elsewhere. `OnTori.additive` verifies lattice
additivity. An injection into a lattice has finite free source over
$\mathbb Z$, and a quotient of the middle lattice is finitely generated, so
all three models exist under the hypotheses of `LatticeAdditive`.

Now suppose $i$ is injective, $\operatorname{im}i=\ker p$, and
$C/\operatorname{im}p$ is finite. `OnTori.finite_cokernel` extends the
lattice invariant to an additive invariant $a$ on finitely generated modules
using the free integral basis of $\mathbb Z[G]$. The exact sequences for
$B\to\operatorname{im}p$ and for $\operatorname{im}p\subseteq C$ give

$$
a(B)=a(A)+a(\operatorname{im}p),\qquad
a(C)=a(\operatorname{im}p)+a(C/\operatorname{im}p).
$$

For rational vector space values `Additive.finiteGroup` kills the last term.
Agreement on lattices and independence of models now give the desired sum.
