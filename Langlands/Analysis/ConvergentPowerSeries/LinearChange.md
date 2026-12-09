# Renaming variables and linear changes of coordinates

- `isConvergent_rename`, `isConvergent_killCompl`: renaming variables along an embedding, and
  killing the variables outside its range, preserve convergence (`pnorm_rename`,
  `pnorm_killCompl_le`).
- `linComp A F` is the convergent series of `z ↦ F (A z)` for a continuous linear map `A`. It is
  built from the Taylor expansion of this analytic function (`exists_isConvergent_of_analyticAt`).
  It is additive, multiplicative and functorial (`linComp_add`, `linComp_mul`, `linComp_linComp`,
  `linComp_id`), and `linCompHom` is the resulting ring homomorphism.
- `exists_shear_regular`: a nonzero convergent series becomes regular in a chosen variable
  `X i` after a shear `z ↦ z + z i • c` with `c i = 0`. Here regular means that some coefficient
  of a pure power of `X i` is nonzero. The proof restricts the series to complex lines through
  the origin and applies the identity theorem.
