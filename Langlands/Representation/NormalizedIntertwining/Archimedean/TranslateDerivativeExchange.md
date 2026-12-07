# Exchanging right derivatives with the translation parameter

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.TranslateDerivativeExchange`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field), `N` a natural number and `h : GL_N(F) → ℂ` a smooth
function. For a list `D = [X_1, …, X_k]` of matrices write `R(D) = R(X_1) ⋯ R(X_k)` for the
iterated right derivative (`iteratedRightDerivative F D`), where
`R(X) φ(y) = d/dt φ(y exp(tX))|_{t=0}` (`rightDerivative (matrixModel F N) X`), and `R(z) h` for
the right translate `y ↦ h(y z)`. Consider the function of two variables

`Θ_D[h](y, z) = (R(D) R(z) h)(y)`.

## Main statements

- `isOpen_unitPairs`: the set of pairs of invertible `N × N` matrices is open.
- `rightDerivative_fst_eq_fderiv hΦ X y z`, `rightDerivative_snd_eq_fderiv hΦ Y y z`: if
  `Φ` is a smooth function on pairs of invertible matrices, then `y' ↦ Φ(y', z)` and
  `z' ↦ Φ(y, z')` are smooth on `GL_N(F)`, and their right derivatives along `X` (resp. `Y`) are
  the Fréchet derivatives `DΦ(y, z)(y X, 0)` (resp. `DΦ(y, z)(0, z Y)`).
- `contDiffOn_fderiv_fst hΦ X`, `contDiffOn_fderiv_snd hΦ Y`: the functions
  `p ↦ DΦ(p)(p_1 X, 0)` and `p ↦ DΦ(p)(0, p_2 Y)` are again smooth on pairs of invertible
  matrices.
- `fderiv_fderiv_fst_snd_comm hΦ X Y hp`: at a pair `p` of invertible matrices, differentiating
  `q ↦ DΦ(q)(q_1 X, 0)` in the direction `(0, p_2 Y)` gives the same value as differentiating
  `q ↦ DΦ(q)(0, q_2 Y)` in the direction `(p_1 X, 0)`.
- `translateDerivative_exchange D hh`: for every word `D` and smooth `h`,
  1. there is a smooth function `Φ` on pairs of invertible matrices with
     `Θ_D[h](y, z) = Φ(y, z)` for all `y, z ∈ GL_N(F)`;
  2. for every `Y` and all `y, z`, the right derivative in `z` along `Y` satisfies
     `R(Y)_z Θ_D[h](y, z) = Θ_D[R(Y) h](y, z)`, that is
     `R(Y)_z (R(D) R(z) h)(y) = (R(D) R(z) R(Y) h)(y)`.
- `contMDiff_iteratedRightDerivative_translate D hh y`: for fixed `y`, the function
  `z ↦ (R(D) R(z) h)(y)` is smooth on `GL_N(F)`.

## Origin

This is the standard fact that left-invariant differential operators acting in one variable
commute with differentiation in a translation parameter: `(R(D) R(z) h)(y)` is a smooth
function of `(y, z)`, and mixed partial derivatives commute. It is used to differentiate a
translation-averaged function `z ↦ ∫ (R(D) R(z) h)(y) dν` under the integral sign.

## Proof

The right derivative of a smooth function on `GL_N(F)` along `X` at `y` equals the Fréchet
derivative of its extension to all matrices (`unitsExtension`) in the direction `y X`
(`rightDerivative_eq_fderiv`, Library module `PrincipalSeriesStability`), and a function that is
the restriction of a function smooth on invertible matrices is smooth on `GL_N(F)`
(`contMDiff_of_contDiffOn`). Applied to the partial functions of `Φ`, with the chain rule for
`A ↦ (A, z)` and `B ↦ (y, B)`, this gives the two `rightDerivative_*_eq_fderiv` lemmas.

`translateDerivative_exchange` is proved by induction on `D`.

- For `D = []`, take `Φ(p) = h̃(p_1 p_2)` where `h̃` is the extension of `h`, which is smooth on
  invertible matrices (`contDiffOn_unitsExtension`). The derivative identity is
  `R(Y)_z h(y z) = (R(Y) h)(y z)`, which holds by associativity `y (z w) = (y z) w` inside the
  definition of the right derivative.
- For `X :: D`, the induction hypothesis gives `Φ` for `D`. Then
  `Θ_{X::D}[h](y, z) = R(X)_y Φ(y, z) = DΦ(y, z)(y X, 0)`, which is smooth by
  `contDiffOn_fderiv_fst`. Its right derivative in `z` along `Y` is
  `D(q ↦ DΦ(q)(q_1 X, 0))(y, z)(0, z Y)`. By the computation in `fderiv_fderiv_fst_snd_comm`
  both sides of that lemma equal the second derivative `D²Φ(p)` evaluated at the two directions
  (the extra first-order terms are `DΦ(p)(0, 0) = 0`), so the symmetry of second derivatives of
  the smooth function `Φ` (`ContDiffAt.isSymmSndFDerivAt`) lets us exchange them. The result is
  `R(X)_y` applied to `DΦ(y, z)(0, z Y) = R(Y)_z Φ(y, z)`, which by the induction hypothesis is
  `Θ_D[R(Y) h](y, z)`; applying `R(X)_y` gives `Θ_{X::D}[R(Y) h](y, z)`.

`contMDiff_iteratedRightDerivative_translate` reads off the smoothness of `z ↦ Φ(y, z)` from
`rightDerivative_snd_eq_fderiv`.
