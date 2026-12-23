# Comparison of local maps modulo rational points and adelic norms

`Langlands.Stabilization.Ordinary.Local.IdeleNormComparisonStatement` isolates
an arithmetic step for comparing copies of a local torus in Arthur, *A stable
trace formula III*, §8, Lemma 8.1, especially (8.4) and (8.7) on pp. 118–122.
Arthur uses character duality. The comparison here uses the Tate–Nakayama
isomorphism to obtain a decomposition in the idèles before taking a closure.

Let $E/F$ be a Galois extension of number fields and $G=\mathrm{Gal}(E/F)$.
Write $J_E$ for the idèles of $E$ and $C_E$ for their quotient by $E^\times$.
Use additive notation for these coefficient modules over the integers (lifted
to the carrier universe). Let $A,D$ be $G$-modules, with $D$ free over the
integers. Assume $a\in H^2(G,A)$ satisfies `Langlands.Tate.IsTateClass`.
For every subgroup $H$, this requires vanishing of $H^1(H,A)$ and generation
of $H^2(H,A)$ by the restriction of $a$, of order $|H|$.

Suppose $f,g:A\to J_E$ are equivariant and the two images of $a$ in
$H^2(G,C_E)$ agree. Then for every $x\in(A\otimes D)^G$ there are
$z\in(E^\times\otimes D)^G$ and $y\in J_E\otimes D$ such that
$$
(f\otimes 1)x-(g\otimes 1)x=(j\otimes 1)z+N_G y,
$$
where $j$ is the principal idèle embedding and $N_G=\sum_{s\in G}s$ is the
norm on the diagonal tensor action. All tensor products are over the integers.

For the intended application $D$ is the cocharacter lattice, $A$ the local
multiplicative group at a place with full decomposition group, and the two
maps insert the same local point at two identified places. The invariant
principal tensor then represents a rational torus point. This formulation
keeps the equality of the images of the local fundamental class explicit.
It makes no assertion about the choice of the local identifications or the
approximation of the norm by bounded rational points. The norm decomposition
alone does not assert the isomorphism (8.7).
