# Cameral groups at a parameter over an extension field

Let \(K/k\) be a field extension. For a split root datum \(P\), write
\(C_k(P)\) for the ring of Weyl invariants on its toral Lie algebra.
Suppose \(a:C_k(P)\to R\) and \(c:C_K(P)\to R\) are ring maps to the
same commutative ring, with \(a\) the restriction of \(c\).
`Cameral.parameterTestIso` identifies the two ways of viewing an
\(R\)-algebra as a \(C_k(P)\)-algebra.

Assume that \(P\) is reduced with finite root index set and finite free
lattices, and that `GoodCharacteristic k b` holds for the chosen base.
`parameterScalarFixed` and `parameterScalarRoot` identify the groups of
equivariant torus maps and their root subgroups at \(a\) and \(c\),
naturally in the test \(R\)-algebra. The root subgroup requires the root
value to equal one at every geometric point fixed by the corresponding
reflection. `parameterScalarRoot_inclusion` shows that the two comparisons
respect the inclusion. The proof replaces \(a\) by the composite defining
its restriction and applies the isomorphisms of `CameralScalarExtension`
to the resulting test algebras.

For a root subdatum \(P\) of \(G\) on the same lattices, restriction along
\(C_k(G)\hookrightarrow C_k(P)\) and its counterpart over \(K\) gives
compatible ambient parameters. Under the same hypotheses on \(G\),
`parameterScalarFixed_transfer` and `parameterScalarRoot_transfer` show
that transfer from \(G\) to \(P\) commutes with these identifications.

For a \(k\)-algebra map \(d:C_k(P)\to K[[t]]\), `arcScalarRoot` uses
`Local.extendArc_apply` to compare the root subgroup at \(d\) with that
at its \(K\)-linear extension. `extendArc_transfer` proves that extending
the restricted arc gives exactly the restriction of the extended arc.
It suffices to check the equality on \(1\otimes f\) because
\(K\otimes_k C_k(G)\to C_K(G)\) is surjective. `arcScalarRoot_transfer`
gives the transfer square on every \(K[[t]]\)-algebra.

These are functorial consequences of the cameral description and the
transfer construction in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Definition 2.4.5 and Proposition 2.5.1, pp. 35–38. The
comparisons here concern split cameral functors. Identifying those functors
with regular centralizer schemes is a separate step.
