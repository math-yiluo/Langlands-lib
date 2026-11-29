# Inflation and invariants for a semidirect decomposition

Renard, *Représentations des groupes réductifs p-adiques*, French edition
of 9 July 2026, defines inflation from the Levi in VI.1.1, printed p. 134
/ PDF p. 140. The Hom calculation after VI.9.7, printed p. 206 / PDF
p. 212, uses its adjunction with unipotent invariants on the algebraic
completion. The inclusion of a smooth representation into its completion
uses the smooth-part comparison of I.1.5, printed p. 10 / PDF p. 16.

For an actual semidirect decomposition \(P=M\ltimes U\) of subgroups
of \(G\), `leviQuotientEquiv` is the quotient identification used by
`IsSemidirectDecomposition.projection`. It sends the class of \(mu\) to
\(m\), and its inverse takes \(m\) to its class in \(P/U\).
`leviInvariantsFunctor` takes the \(U\)-invariant subspace of an
algebraic complex representation of \(P\) and gives it the \(M\)-action
through that inverse. `leviInflationInvariantsAdjunction` applies the
identified quotient adjunction to \(P/U\simeq M\).

For a topological group, composing with the smooth-part adjunction
on \(M\) gives `inflationSmoothInvariantsAdjunction`. It identifies a
\(P\)-intertwiner from the inflation of a smooth Levi representation
with an \(M\)-intertwiner to the smooth part of the invariant subspace.
When the projection is continuous, the same pullback is smooth on \(P\).
The smooth \(P\)-category is full in the algebraic \(P\)-category, so
the adjunction restricts to smooth \(P\)-representations.
Composing this restriction with the smooth-part adjunction on \(P\)
gives another adjunction with the same inflation functor to algebraic
\(P\)-representations. Uniqueness of right adjoints gives
`smoothLeviInvariantsIso`, which compares the two ways of taking smooth
Levi invariants in the Hom calculation. The representation carrier
universe is independent of the ambient group universe.
