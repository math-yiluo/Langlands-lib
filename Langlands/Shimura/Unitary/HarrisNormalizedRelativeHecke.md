# Double-coset operators and the normalized relative comparison

This module shows that the comparison `normalizedRelativeToSectionCohomology`
of `HarrisNormalizedRelativeCohomology` commutes with the double-coset
operators \([U g U]\). The comparison maps unitary relative cohomology with
automorphic tensor coefficients into group cohomology with normalized
complex section coefficients. The data are as in that module: division
data, a fixed finite level \(U\), a positive real scalar character
\(\chi\), and a finite-dimensional real-group coefficient representation
with unitary differential and inverse positive real scalar character.

`harrisLevelForm_doubleCoset_apply` evaluates the double-coset operator on
a \(U\)-fixed automorphic form of character \(\chi\). By
`heckeOperator_apply_out` it is the sum over coset representatives
\(k_c\) of \(U/(U \cap gUg^{-1})\) of right translation by \(k_c g\). Its
value at \((x_\infty, x_f)\) is therefore
\(\sum_c f(x_\infty, x_f k_c g)\).
`normalizedAutomorphicEval_doubleCoset` is the same identity for the
evaluation of automorphic tensors. The real coordinate, and hence the
coefficient action, does not change.

The double-coset element of the level Hecke algebra acts on the fixed
forms by an intertwiner of the actual archimedean pair
(`hecke_mem_coefficientIntertwiners`). Restricting along
`actualUnitaryPairInclusion` gives `normalizedFormsHecke`, an intertwiner
of the unitary pair actions on fixed forms. `normalizedTensorHecke`
tensors it with the identity of the coefficients. This is the coefficient
map from which `fixedLevelTensorCohomologyModule` builds the Hecke action
on relative cohomology.

By `normalizedCochainBallForm_hecke`, the ball form of the image of an
alternating map in a sign frame at finite point \(g_0\) is the sum of the
ball forms at the points \(g_0 k_c g\). Inside the ball this follows from
`normalizedCochainBallForm_apply` and the evaluation identity. Outside the
ball both sides vanish. The finite right class of \(g_0 k_c g\) is
\(g_0\) times the coset point of \(c\). Thus
`normalizedCocycleForms_hecke` identifies the closed section of the image
of a cocycle with the finite double-coset sum `normalizedLevelHecke` of the
closed section of the cocycle. This sum is the underlying map of
`normalizedInvariantClosedFormsHecke`
(`normalizedInvariantClosedFormsHecke_val`).

On a cocycle representative, the map on relative cohomology is represented
by the composite cocycle. The comparison applies
`normalizedInvariantFormsToCohomology` to the closed section of a
representative. `normalizedInvariantFormsToCohomology_hecke` intertwines
the closed-form sum with `normalizedLevelCohomologyHecke`. Together these
give `normalizedRelativeToSectionCohomology_hecke_mk` on representatives
and `normalizedRelativeToSectionCohomology_hecke` as an equality of linear
maps.
