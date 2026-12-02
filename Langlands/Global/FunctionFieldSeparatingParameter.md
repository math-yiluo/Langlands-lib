# Separating parameters of a function field

The module `Langlands.Global.FunctionFieldSeparatingParameter` collects the facts about
Kähler differentials of a function field `F` over a field `k` that are used to choose a
rational subfield `k(y) ⊆ F` over which `F` is finite and separable. They are part of
the classical theory of separating transcendental elements: for a function field of one
variable over a perfect field, `Ω[F⁄k]` is one-dimensional over `F`, and an element
`y` is a separating transcendental element exactly when `dy ≠ 0`. The module proves
the parts of this that are needed, in the following forms.

## Differentials over a field

Here `k` and `F` are fields and `F` is a `k`-algebra.

- `kaehlerD_eq_zero_of_isAlgebraic`: if `k` is perfect and `y` is algebraic over `k`,
  then `D k F y = 0`. The minimal polynomial `p` of `y` is separable, so `p'(y) ≠ 0`,
  and `0 = d(p(y)) = p'(y) dy` (`Derivation.map_aeval`).
- `transcendental_of_kaehlerD_ne_zero`: over a perfect field, `dy ≠ 0` makes `y`
  transcendental.
- `exists_eq_smul_kaehlerD`: if `Ω[F⁄k]` has a basis indexed by `Fin 1` and `dy ≠ 0`,
  then every differential is `c • dy` for some `c ∈ F`.
- `kaehlerD_mul_ne_zero`: if `dx ≠ 0`, `b ≠ 0` and `db = 0`, then `d(xb) ≠ 0`, since
  the Leibniz rule gives `d(xb) = x db + b dx = b dx`.

## Vanishing of relative differentials

Here `A` is a commutative `k`-algebra, `F` is an `A`-algebra and the scalar tower
`k → A → F` commutes, and `y ∈ A` is such that every element of `Ω[F⁄k]` is an
`F`-multiple of `d(y)` (the image of `y` in `F`).

- `subsingleton_kaehlerDifferential_of_forall_eq_smul` proves `Ω[F⁄A] = 0`. The module
  `Ω[F⁄A]` is spanned by the differentials `D A F z`; the comparison map
  `KaehlerDifferential.map k A F F` sends `D k F z` to `D A F z`, and `D k F z = c • D k F y`
  is sent to `c • D A F y = 0` because `y` comes from `A`.
- `formallyUnramified_of_forall_eq_smul` restates this as `Algebra.FormallyUnramified A F`.
- `finite_of_forall_eq_smul` and `isSeparable_of_forall_eq_smul`: if moreover `A` is a
  field and `F` is essentially of finite type over `k` (hence over `A`, by
  `Algebra.EssFiniteType.of_comp`), then `F` is a finite and separable extension of `A`.
  These are Mathlib's `Algebra.FormallyUnramified.finite_of_free` and
  `Algebra.FormallyUnramified.isSeparable`: an essentially finite type, formally
  unramified algebra over a field is finite and separable.

## Function fields

Here `F` is a function field over `k` in Mathlib's sense (`FunctionField k F`: a finite
extension of the rational function field `RatFunc k`, with the scalar tower
`k → RatFunc k → F`).

- `essFiniteType_functionField`: `F` is essentially of finite type over `k`, because
  `RatFunc k` is a localization of `k[X]` and `F` is finite over `RatFunc k`.
- `isTranscendenceBasis_algebraMap_X`: the image of the variable `X` in `F` is a
  transcendence basis of `F` over `k`, by `IsTranscendenceBasis.polynomial` and two
  applications of `IsTranscendenceBasis.algebraMap_comp` along algebraic extensions.
- `exists_basis_kaehlerD`: if `k` is finite, there is `x ∈ F` such that `dx` is a basis
  of `Ω[F⁄k]` (indexed by `Fin 1`). A finite field is perfect, so Mathlib's
  `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` gives a finite
  transcendence basis `s` over which `F` is separable; comparing cardinalities with the
  transcendence basis `{X}` (`IsTranscendenceBasis.lift_cardinalMk_eq`) shows
  `s = {x}`. The differential `dx` is then a basis by
  `exists_basis_differentials_of_separating_transcendenceBasis_basis` from the
  `WeilConjectures` package, whose separable-extension hypothesis holds because every
  finitely generated subextension of `F/k` is essentially of finite type over the
  perfect field `k`.
