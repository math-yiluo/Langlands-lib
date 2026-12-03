# Relative cohomology and fixed-level Hecke actions

Let the finite action on a coefficient module commute with the
archimedean group and Lie algebra actions. `fixedLevelGroupAction` and
`fixedLevelLieAction` restrict these two actions to the vectors fixed by
a subgroup \(U\) of the finite group. Each archimedean operator is an
intertwiner for the finite action. Functoriality of `heckeAct` shows that
its restriction commutes with the Hecke algebra of \(U\).

For an equivariant tensor map \(\Psi\), `fixedLevelTensorEvaluation`
sends a fixed finite vector \(z\) to the coefficient map
\(v\mapsto\Psi(v\otimes z)\) with values in the fixed target. Fixing \(v\)
gives a finite intertwiner in the remaining variable, so the evaluation
commutes with `heckeAct` in that variable. If \(\Psi\) is injective and
\(z\ne 0\), the evaluated map is injective. For this, apply a linear
functional with value \(1\) on \(z\) to the finite tensor factor.

`fixedLevelTensorCohomologyModule` gives the Hecke algebra action on
relative cohomology after tensoring the fixed target with a coefficient
representation. An intertwining retraction of one evaluated map remains
a retraction after this tensor product. If the source tensor cohomology
in degree \(q\) is nonzero, `nontrivial_fixedLevelTensorCohomologyHom_of_split_eval`
uses this retraction and evaluation of a nonzero class to obtain a
nonzero Hecke-linear map from the fixed finite vectors into the target
relative cohomology. The splitting is a hypothesis of this result.
