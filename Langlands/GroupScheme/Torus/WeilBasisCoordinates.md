# Realizing specified characters as Weil coordinates

`WeilBasisCoordinatesStatement` asks for a presentation of a torus which records
the values of the characters in a prescribed basis. In the application to the
open cell of a quasi-split simply connected group, the basis of interest consists
of fundamental weights. Their individual values specify the coordinates for the
ideal and archimedean conditions on the torus.

Let $L/k$ be finite Galois. Let $T$ be a commutative group scheme over $k$
whose base change to $L$ is a split torus. Suppose $b$ is a basis of its
character lattice over $L$, indexed by a finite set $I$, and that the Galois
group permutes the basis. Then there should be a finite family of intermediate
fields $E_i$ and an isomorphism over $k$
$$
 a:T\longrightarrow \operatorname{Res}_{(\prod_i E_i)/k}\mathbb G_m.
$$
The conclusion includes a bijection $e$ from the disjoint union of the sets of
$k$-embeddings $E_i\to L$ to $I$. Under this bijection the Galois action on the
basis is postcomposition on embeddings. On every $L$-scheme $Y$ and every
$x\in T_L(Y)$, evaluating $b_{e(i,\tau)}$ at $x$ gives the $(i,\tau)$ coordinate
of $a_L(x)$ as a unit of $\Gamma(Y,\mathcal O_Y)$. The family is indexed in Lean
by a universe lift of `Fin n`, with $n=0$ allowed.

This is a refinement of the construction in `InducedWeilDecompositionProof`.
That construction uses finite Galois orbits to select the intermediate fields
and descends an equivariant isomorphism of character lattices. Keeping the
pullback on characters allows one to test it on each coordinate projection.
