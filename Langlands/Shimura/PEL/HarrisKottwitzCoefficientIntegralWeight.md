# The original integral coefficient weight in the Harris chart

`harrisCoefficientMatrixLie D C ρ` is the original coefficient Lie action
`unitaryCoefficientLie D C ρ` on `ℂ ⊗[L] W`, viewed as an action of the
product over the real places of the complex matrix Lie algebras
`gl_n(ℂ)`. Its negated dual is the contragredient action
`harrisCoefficientDualMatrixLie D C ρ`
(`harrisCoefficientDualMatrixLie_eq_neg_dual`).

Throughout, `W` is finite-dimensional over `L` and `ρ` is irreducible
after scalar extension to `ℂ` (`IsIrreducibleCoefficient D ρ`). Under these
hypotheses `isIrreducible_harrisCoefficientMatrixLie` shows that the matrix
Lie action is irreducible, since it has the same invariant subspaces as
the unitary coefficient Lie action.

`exists_harrisCoefficientIntegralHighestWeight` gives a highest-weight
vector `v` of the product action, in the sense of
`IsProductHighestWeightVector`, whose weight has integer coordinates
`μ i j`. At each place `i` the coordinates `μ i` are non-increasing. For
the integrality, each diagonal coordinate idempotent `X` acts on `v` by
its weight coordinate `b`. In finite dimension the transpose of `ξ X` has
an eigenfunctional with the same eigenvalue, so the contragredient action
of `X` has the eigenvalue `-b`. The Library theorem
`exists_int_eigenvalue_harrisCoefficientDualMatrixLie` makes that
eigenvalue an integer. The differences of consecutive coordinates are
natural numbers by the general highest-weight theorem, which gives
monotonicity.

Let `χ` be the central character of the original coefficient
representation, and let `z` be a central real point of multiplier one
whose matrix in the Harris chart is `u` times the identity at the place
`i` and the identity at every other place, for `u` on the unit circle.
`inv_centralCharacter_eq_zpow_neg_sum_harrisCoefficientHighestWeight`
shows that `(χ z)⁻¹` is `u` to the power `-(∑ p, μ i p)`. The identity
matrix at place `i` and zero elsewhere is central in the product Lie
algebra and acts on `v` by `∑ p, μ i p`. Its eigenspace for this
eigenvalue is invariant under the irreducible action, so the generator
acts by this scalar on the whole module. On a highest-weight functional of
the contragredient the generator therefore acts by `-(∑ p, μ i p)`. The
Library theorem
`inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight`
expresses `(χ z)⁻¹` through the coordinate sum of that dual weight.
