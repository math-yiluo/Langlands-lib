# Intertwiners out of a filtration with distinct central characters

Let \(A\) be a representation over an infinite field with a finite filtration
whose successive quotients have distinct central characters \(\chi_i\).
The theorem `splitting_of_distinct_centralCharacters` identifies \(A\) with
the direct sum of its central character spaces and identifies each space
with the corresponding successive quotient. Let \(\pi\) have central
character \(\omega\). An intertwiner \(f:A\to\pi\) kills the space for
\(\chi_i\ne\omega\). The proof chooses a central element at which the
characters differ and uses equivariance to show that the nonzero difference
of the two scalars kills \(f(v)\).

If no \(\chi_i\) equals \(\omega\), these spaces span \(A\), so
`rank_intertwiningMap_eq_zero` gives rank zero. For \(\chi_i=\omega\),
`centralRestrictionEquiv` restricts the map to the \(i\)-th central character
space. Its inverse extends by zero using the equivariant projection along
the other character spaces. `rank_intertwiningMap_eq_graded` composes this
equivalence with transport along the isomorphism with the \(i\)-th
successive quotient. These rank formulas are consequences of central-character
splitting and require only a scalar action on the target.
