# Twisted Levi subgroups from invariant dual cocharacters

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.3, p. 60, proof of (1), use the description of a dual Levi as
the commutant of a connected torus. `Langlands.Endoscopy.MW.ChartLeviStatement`
gives a version starting with one invariant cocharacter and a triplet.

Let $F$ have characteristic zero. Fix Galois pinning data $d$ over its
algebraic closure, a continuous homomorphism $\rho$ of a topological group
$W$ to the absolute Galois group and a triplet for $(d,\rho)$. There is a
single `MatrixChart` with closed extension $L$ and algebraic self-adjoint
kernel $H$ equal to the image of the dual. The kernel has no nontrivial
normal subgroup of unipotent matrices.

Take any character $x$ of the pinned torus fixed by the star action of
$\rho(W)$ and by the inverse based twist. The inverse occurs because the
dual twist is contravariant. Write $i$ for the corresponding cocharacter
of the dual torus in this representation and $A=i(\mathbb C^\times)$.
The subgroup
$$
  \mathcal M=\{(g,w)\in L\mid ga=ag\text{ for all }a\in A\}
$$
is closed, contains the chart's Weil section, and is preserved by the twist
and its inverse. Its kernel $M$ is connected, algebraic and stable under
conjugate transpose. The assertion `DefiningCocharacter` says that
$M=Z_H(A)$ and $A$ lies in the part $J$ of $Z(M)$ fixed by conjugation by
$\mathcal M$ and by the twist. The assertion `IsJointLevi` gives
$M=Z_H(J^\circ)$, where the component is taken in the usual complex
topology. Indeed $A$ is connected, and $J$ centralizes $M$.

The statement concerns the dual subgroup in the given chart. Identifying
a particular rational Levi space with such coordinates is a separate step.
