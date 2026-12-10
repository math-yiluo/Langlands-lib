# Root characters on exponentials

Module: `Langlands.Representation.RealReductive.CartanRootCharacterExp`.

For `R : RealReductiveGroup 𝔸 G` with Lie algebra `𝔤` and complexification
`𝔤_ℂ = ℂ ⊗_ℝ 𝔤` (`complexLieAlgebra`), this module computes the complexified adjoint action
`complexAdjoint` of an exponential on an eigenvector of `ad(1 ⊗ Y)`, and deduces the value of a
root character `ξ_α = cartanRootCharacter 𝔥 α` on `exp(𝔥 ∩ ⁰𝔤)`.

## Main results

- `complexAdjoint_exp_of_lie_eq_smul`: if `Y ∈ 𝔤`, `X ∈ 𝔤_ℂ` and `[1 ⊗ Y, X] = c X`, then
  `Ad(exp Y) X = e^c X`.
- `complexAdjoint_eq_cartanRootCharacter_smul_of_finrank_one`: if the root space `𝔤_α` of `α` is
  one-dimensional, every `h` in the Cartan subgroup `B` acts on `𝔤_α` by the scalar `ξ_α(h)`. The
  root character is defined as the determinant of `Ad(h)` on `𝔤_α`, and on a line an operator is
  multiplication by its determinant.
- `cartanRootCharacter_cartanZeroExp_of_finrank_one`: if `𝔤_α` is one-dimensional and `b ∈ B` equals
  `exp Y` for `Y ∈ 𝔥 ∩ ⁰𝔤` (`cartanZeroExp`), then `ξ_α(b) = e^{α(Y)}`. Take a nonzero
  `X ∈ 𝔤_α`: `[1 ⊗ Y, X] = α(Y) X`, so `Ad(exp Y) X = e^{α(Y)} X` by the first item, while
  `Ad(b) X = ξ_α(b) X` by the second.
- `complexRe`, `complexIm`: the real-linear maps `𝔤_ℂ → 𝔤`, `z ⊗ A ↦ Re(z) A` and
  `z ⊗ A ↦ Im(z) A`, with `X = 1 ⊗ Re X + i ⊗ Im X` (`eq_one_tmul_complexRe_add`) and their
  behaviour under scalars (`complexRe_smul`, `complexIm_smul`) and brackets with `1 ⊗ Y`
  (`complexRe_lie`, `complexIm_lie`).

## Proof of `complexAdjoint_exp_of_lie_eq_smul`

Write `X = 1 ⊗ A + i ⊗ B` with `A = Re X` and `B = Im X` in `𝔤`. Comparing real and imaginary
parts of `ad(1 ⊗ Y)^n X = c^n X` gives `ad(Y)^n A = Re(c^n) A − Im(c^n) B` and
`ad(Y)^n B = Im(c^n) A + Re(c^n) B`. On `𝔤`, `Ad(exp Y)` is the exponential of the continuous
operator `ad(Y)` (`adjoint_exp_apply`, with `continuousAd`), and the complexified `Ad` acts on
`z ⊗ A` by `z ⊗ Ad(·) A` (`complexAdjoint_tmul`). Summing the exponential series gives
`Ad(exp Y) A = Re(e^c) A − Im(e^c) B` and
`Ad(exp Y) B = Im(e^c) A + Re(e^c) B`, which together say `Ad(exp Y) X = e^c X`.
