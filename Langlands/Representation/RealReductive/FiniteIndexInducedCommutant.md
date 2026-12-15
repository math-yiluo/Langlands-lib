# Irreducibility by disjointness for normal finite-index induction

Let $H$ be a normal subgroup of finite index in $G$. Assume that $\pi$ is a
topologically irreducible unitary action of $H$ on a complex Hilbert space
$E$. Assume also that for every $g\notin H$ the only bounded intertwiner
from $\pi$ to $h\mapsto\pi(ghg^{-1})$ is zero. Then
`isTopologicallyIrreducible_finiteIndexInducedAction` gives topological
irreducibility on the Hilbert sum indexed by $G/H$.

This is a direct consequence of the coordinate description in
`FiniteIndexInducedTrace` and the unitary Schur lemma
`exists_eq_scalar_of_unitary_commute`. For a bounded endomorphism $T$ of
the sum, `finiteIndexInducedColumn` inserts a vector using the corrected
inclusion at the identity coset, applies $T$, and evaluates at a coset $q$.
When $T$ commutes with the induced action, this block intertwines $\pi$ with
its conjugate by the chosen representative of $q$. Disjointness kills
every block away from the identity. At the identity, evaluation corrected
by the action of its representative gives an endomorphism commuting with
$\pi$, hence a scalar. The translates of the identity projection sum to
the identity, so the same scalar works on the entire space.

For a closed invariant subspace the orthogonal projection commutes with
the action by unitarity. If the subspace contains a nonzero vector, the
projection fixes that vector, forcing its scalar to be one. Nontriviality
of the induced space follows from the split inclusion of $E$.
