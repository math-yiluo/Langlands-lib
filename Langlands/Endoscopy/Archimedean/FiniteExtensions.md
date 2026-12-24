# Finitely many representations over a subgroup constituent

Let $H$ be a normal subgroup of finite index in a topological group $G$, and
let $\sigma$ be an irreducible unitary Hilbert representation of $H$. Suppose
$Q$ is any set of irreducible unitary Hilbert representations $\pi$ of $G$
for which there exists a nonzero bounded complex-linear intertwining map
from $\sigma$ to the restriction of $\pi$ to $H$.

`FiniteExtensionsStatement` says that some finite subset of $Q$ represents
all of $Q$ up to unitary equivalence. The choice within $Q$ allows additional
conditions on the representations, for example a specified compact type.

This is a derived reduction for the finiteness argument of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
IV.3.4 (1), p. 461, when passing from an identity component to the full
group. The finite-index Frobenius sum produces a nonzero map from the
induced action to each $\pi$. The finite orthogonal decomposition in
`Langlands.Representation.Archimedean.FiniteIndexInductionDecomposition`
then supplies a finite list of possible irreducible models. This argument
uses only group actions for the induction step and requires no openness
hypothesis on $H$.
