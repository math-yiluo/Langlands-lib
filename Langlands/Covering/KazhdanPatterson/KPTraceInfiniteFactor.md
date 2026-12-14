# The archimedean action along the KP splitting

Fix a KP trace cover in rank $r+1$ with $r>0$ under Mezo's first
assumption. Let $R$ be a representation on a complex Hilbert space on
which the covering coefficients act by the specified genuine character.
Suppose its restriction along the chosen infinite section is unitary
and continuous. Let $W$ be a closed irreducible invariant subspace for
the pure archimedean subgroup, the inverse image of the infinite part.

`traceInfiniteLift` takes the section with codomain restricted to this
subgroup. For any element of the subgroup, lift the infinite component
of its projection. The new element has the same adelic projection, so
their quotient is a coefficient. Consequently any subspace of $W$
invariant under the lifted action is invariant under the entire pure
archimedean subgroup, since scalar multiplication preserves it.
`traceFactor_irreducible` uses this observation to show that `traceFactor`,
the action on $W$ along the section, is irreducible and unitary.

The infinite kernel on the ambient space commutes with the finite action
and restricts to the integrated kernel on $W$. This follows by integrating
the respective intertwining identities. `archimedeanUnitaryTraceClass`
provides a trace-class operator on $W$ with the same vectorwise integral,
so the two operators on $W$ agree. `summand_infiniteFactor` specializes
these facts to a genuine discrete summand of the automorphic quotient,
using genuineness and continuity of the infinite orbit maps. The choice
of $W$ is an input. Its action works for every smooth compact kernel.
