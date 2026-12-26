# Evaluating torus points above the splitting field

Arthur, *A stable trace formula III*, §8, Lemma 8.1 and its proof
(pp. 118–124), compares functions on local groups of a global torus.
To use one cocharacter lattice for the rational and local groups, take a
splitting field $E/F$ and an extension $L/E$, for example a completion of
$E$. This module states the algebraic comparison before taking Galois
invariants. It is a derived step in the tensor description of these groups.

Write $D=X_*(T_E)$. The linear map `TorusNorm.towerEvaluation` extends
cocharacters to $L$ and uses `coefficientEvaluation` there. The tensor
product uses a universe lift of the integers and the multiplicative groups
are written additively. `TorusTowerEvaluationStatement` asserts that if
$T_E$ is a split torus this map is a bijection
$$
L^\times\otimes_{\mathbb Z} D \longrightarrow T(L),
\qquad x\otimes\nu\longmapsto\nu_L(x).
$$
For $x$ from $E^\times$ the value is the image of the corresponding point
of $T(E)$. If $F$-automorphisms $\tau$ of $L$ and $\sigma$ of $E$ agree
along the inclusion, the tensor $\tau(x)\otimes\sigma(\nu)$ evaluates to
$\tau(\nu_L(x))$. These compatibilities on pure tensors express naturality
of evaluation and the Galois action on the cocharacter lattice. The
bijection uses invariance of the lattice of a split torus under field
extension. No choice of split coordinates occurs in the map.
