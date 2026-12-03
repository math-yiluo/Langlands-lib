# Central character spaces of Harris similitude automorphic forms

Let \(z:Z\to K_\infty\) have central image in \(K_\infty\) and trivial
adjoint action on the complex Lie algebra. The character \(\chi:Z\to
\mathbb C^\times\) defines `automorphicCharacterForms`, the subspace of
`D.automorphicForms C` where right translation by \(z(a)\) equals scalar
multiplication by \(\chi(a)\). Centrality gives the action of \(K_\infty\)
on this subspace. Compatibility with the adjoint action lets the Lie
algebra act on it, and commutation of archimedean and finite translations
restricts the finite-adelic action. The two archimedean actions still
commute with the finite-adelic action after restriction.

The coefficient module \(\mathbb C\otimes_K W\) has an analogous
subspace `coefficientCharacterVectors`, with restricted actions from
`coefficientKRepresentation` and `coefficientLie`. Its construction uses
the actual action of the algebraic coefficient representation.

For a subgroup \(U\) of the finite-adelic group, the two archimedean
actions on the \(U\)-fixed automorphic forms of character \(\chi\) are
`automorphicCharacterLevelKAction` and `automorphicCharacterLevelLieAction`.
Their relative cohomology after tensoring with the coefficient subspace
of character \(\chi^{-1}\) is `automorphicCharacterLevelCohomology`.
`automorphicCharacterLevelCohomologyModule` gives it the Hecke algebra
action induced by the finite-adelic action on the fixed automorphic forms.
