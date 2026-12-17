# Components of fixed centres for a Levi inclusion

`LeviCenterProductStatement` is a version in dual torus coordinates of the component calculation in J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §1.6 (2), p. 110, as used in §6.3 on pp. 163, 165–166 and 169 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The version here works directly with simultaneous fixed points of a single finite group of based automorphisms. For the twisted Levi pair the action includes the twist as well as the Galois action.

In a pinning adapted to the Levi, let $J$ be its stable subset of the simple roots of a based datum $H$. `standardFixedCenter` imposes triviality on the corresponding simple coroots and invariance of the torus point under the finite group. Simple coroots suffice because they generate the coroot lattice of the standard Levi. The full set of simple roots gives the analogous fixed centre for the ambient group. `IsLeviCenterPair D R S` presents the two subgroups in this form in a common embedded torus, with $R$ the Levi centre and $S$ the ambient centre. The embedding into the dual torus for $D$ is given by a surjection on character lattices. This formulation allows the two centres to lie in a torus of smaller rank than the chosen ambient coordinates.

The assertion is that both subgroups are defined by integral character equations, $S\subseteq R$, and
$$
R=S R^0.
$$
Here $R^0$ is the component of the identity of the simultaneous fixed points in the complex topology. The product means that every component of $R$ meets $S$. The calculation uses the permutation of the simple coroots by the finite action. No connectedness hypothesis on the fixed centres is made.
