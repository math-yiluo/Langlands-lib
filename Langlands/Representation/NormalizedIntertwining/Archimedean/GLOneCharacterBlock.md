# The block of `GL_1(F)` of a character

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock`.

Let `F` be `ℝ` or `ℂ` (`RCLike F`). The module `Archimedean.GLOneBlockCharacter` shows that
every irreducible admissible block of `GL_1(F)` is spanned by `g ↦ η(det g)` for a character
`η` of `Fˣ`. This module proves the converse: for a smooth character `η` of polynomial growth, the
line spanned by `g ↦ η(det g)` is a block of `GL_1(F)` (a space of smooth functions of moderate
growth, stable under right translations and right derivatives) whose `(𝔤, K)`-module is
irreducible and admissible. Over `ℝ` and `ℂ` every continuous character of `Fˣ` is such a
character. These are the standard facts that the one-dimensional representations of
`GL_1(F) = Fˣ` are its quasi-characters. They realise the characters of a principal series as
blocks of size one.

All declarations are in the namespace `Langlands.NormalizedIntertwining.Archimedean.GLOneBlock`.

## Definitions

- `detChar η : GL_1(F) → ℂ`, `g ↦ η(det g)`.
- `IsSmoothCharacter η` for `η : Fˣ → ℂ`: `η 1 = 1`; `η(ab) = η(a) η(b)`; `detChar η` is smooth
  on the manifold `GL_1(F)`; and there are reals `C`, `a` with `‖η(x)‖ ≤ C ‖x‖^a` for all
  `x ∈ Fˣ`.
- `characterBlock hη : Block F 1` for `hη : IsSmoothCharacter η`: its space is the `ℂ`-span of
  `detChar η`.
- `toContinuousCharacter η hc h1 hmul : Fˣ →ₜ* ℂˣ`: a continuous function `η` with `η 1 = 1` and
  `η(ab) = η(a) η(b)`, viewed as a continuous homomorphism to `ℂˣ`. Its values are units because
  `η(x) η(x⁻¹) = 1`, and the inverse `x ↦ η(x⁻¹)` is continuous.

## Main results

- `norm_matrix_fin_one`, `det_val_fin_one`: for a `1 × 1` matrix the operator norm is the norm of
  its entry, and for `g ∈ GL_1(F)` the determinant is the entry of `g`.
- `norm_det_rpow_le_unitHeight`: `‖det g‖^a ≤ ‖g‖_H^⌈|a|⌉` on `GL_1(F)`, where `‖·‖_H` is the
  Library's `unitHeight`. Writing `x = ‖g₀₀‖`, both `x` and `x⁻¹` are bounded by `‖g‖_H ≥ 1`. The
  proof bounds `x^a` by `x^{|a|}` when `x ≥ 1` and by `(x⁻¹)^{|a|}` when `x < 1`.
- `rightTranslation_detChar`: `R(g) detChar η = η(det g) · detChar η`.
- `rightDerivative_detChar`: the right derivative of `detChar η` along `X` is the constant
  `(X detChar η)(1)` times `detChar η`. The value at `g` is the derivative at `1` of the right
  translate by `g`, which by `rightTranslation_detChar` is `η(det g)` times `detChar η`.
- The fields of `characterBlock`: smoothness of the multiples of `detChar η`, stability under
  right translation and right derivatives by the two previous results, and moderate growth with
  constant `‖c‖ C` and height exponent `⌈|a|⌉` for `c · detChar η`, by
  `norm_det_rpow_le_unitHeight`.
- `kFinite_characterBlock`: the `K`-finite vectors of `characterBlock hη` are the whole line
  spanned by `detChar η`, since its `K`-translates stay in that line.
- `characterBlock_apply`: every `K`-finite vector `v` satisfies `v(g) = η(det g) v(1)`.
- `isIrreducibleAdmissible_characterBlock`: the block is irreducible and admissible. Its space of
  `K`-finite vectors has dimension one (`detChar η ≠ 0` because `detChar η 1 = 1`), so it is
  nontrivial and every submodule is `⊥` or `⊤`; admissibility holds because the whole space is
  finite-dimensional.
- `isSmoothCharacter_real`: over `ℝ`, a continuous `η` with `η 1 = 1` and `η(ab) = η(a) η(b)` is
  a smooth character of polynomial growth. By `exists_realCharacterParameters` it is
  `x ↦ (x/|x|)^p |x|^c` with `p ∈ {0, 1}`. Smoothness of `detChar η` is
  `RealPrincipalSeries.contMDiff_realDetCharacter` for `n = 1`, and `‖η(x)‖ = |x|^{Re c}`.
- `isSmoothCharacter_complex`: the same over `ℂ`. By `exists_complexCharacterParameters` it is
  `z ↦ (z/‖z‖)^n ‖z‖^{2c}` with `n ∈ ℤ`. Smoothness is
  `ComplexDeterminantTwist.contMDiff_detCharacter` for `n = 1`, and
  `‖η(z)‖ = ‖z‖^{2 Re c}`.
