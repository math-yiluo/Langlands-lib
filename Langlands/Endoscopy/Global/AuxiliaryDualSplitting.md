# Splitting sections and pinned actions

`Langlands.Group.MatrixTorusExtension.Pinned` expresses the matrix conditions
obtained from the torus and root part of `IsSplittingSection`, allowing the
pinning to use its own chart.
The lattice is finite free, the simple roots are linearly independent and
expand every root up to sign with nonnegative coefficients, and each
specified root homomorphism is carried to the root homomorphism for the
transformed root. The action on the torus is dual to the lattice action.

`pinned` takes the torus, root set and root homomorphisms directly from a
splitting section. `ZDual.isChart` gives the matrix chart. A section
normalizes the dual group by `ZDual.normalizes_dual`. The lattice automorphism
for a Galois element has inverse the action of the inverse Galois element,
so forward stability of the simple roots gives equality of the two sets.

`inner_action` compares chosen sections with `ZDual.Intertwines`. For a
target section value, the latter supplies a source lift acting compatibly.
Its quotient by the chosen source section value lies in the source dual
group by `ZDual.div_mem_dual`. Conjugation by that quotient is the inner
automorphism relating the two actions.
