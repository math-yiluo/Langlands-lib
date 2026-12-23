# Casimir operators on families of evaluations

For a family $T_z$ of complex endomorphisms of spaces $W_z$,
`familyPrecomp` acts on families $L_z:W_z\to V$ of complex linear maps
by $L_z\mapsto L_z\circ T_z$. These operators commute for pointwise
commuting families, and commute with pointwise scalar multiplication.
`aeval_familyPrecomp` identifies evaluation of a polynomial in the
precomposition operator with precomposition by that polynomial in
$T_z$. The proof first treats powers by induction, then adds monomials.

For a unitary inducing representation and a parameter map $p$, `evalCentral`
and `evalLeviCasimir` specialize this construction to the adjusted ambient
Casimir and the zero Levi Casimir for $Q$ on the smooth induced spaces
at $p(z)$. They commute by `indCentral_commute_levi`. The sum formulas
express each product of two derivatives as two precompositions in reversed
order. For the ambient operator one also subtracts multiplication by
the split scalar at $p(z)$.

When $p$ is entire, `evalCentral_mem` and `evalLeviCasimir_mem` prove
preservation of `extendibleEvaluations` for any two parameter sets.
Indeed, that submodule is closed under each derivative precomposition
and under multiplication by entire functions, which include the composite
of the split scalar with $p$.
