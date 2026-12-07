# Flat sections of inductions of character blocks

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesFlatSection`.

Fix a field `F` with `RCLike F` (`ℝ` or `ℂ`), a block shape `B` of `N` with `m` blocks, the
standard upper block parabolic `P = U M` with block Levi `M = ∏_i GL_{N_i}(F)`, and
`K = U(N)` or `O(N)` (`unitaryCompact F N`). Write `|·|_F` for the normalized absolute value
(`normalizedDeterminantAbs`, `|x|_ℂ = |x|²`).

In the analytic theory of intertwining operators (for instance Knapp, *Representation Theory of
Semisimple Groups: An Overview Based on Examples*, Chapter VII) the induced
spaces `I(π, s)` are identified for all `s` by restriction to `K`, and a "flat section" is the
family of functions `f_s ∈ I(π, s)` with a fixed restriction to `K`. This module constructs flat
sections by multiplying by an explicit weight, for inductions of character blocks.

## Definitions

- `FlatSection.leviPower B t`, for `t ∈ ℂ^m`: the character `a ↦ ∏_i |det a_i|_F^{t_i}` of `M`
  (`leviPower_mul`, `leviPower_one`, `leviPower_ne_zero`).
- `FlatWeight F B`: smooth real functions `L_i` on `GL_N(F)` (smooth for the manifold structure
  `matrixModel F N`) with `L_i(u a k) = log |det a_i|_F` for `u ∈ U`, `a ∈ M`, `k ∈ K`. By the
  Iwasawa decomposition `GL_N(F) = U M K` such functions are unique; the structure records their
  smoothness, which is not automatic from the formula. The module constructs no instance.
- `FlatWeight.toFun h t`: the weight `h_t(g) = exp(∑_i t_i L_i(g))`.
- `FlatWeight.flat h t f`: the function `g ↦ h_t(g) f(g)`.

## Main results

Let `h` be a flat weight and `t ∈ ℂ^m`.

- `FlatSection.inducingCharacter_add`: the inducing character of `I(π, s + t)` is
  `leviPower B t` times that of `I(π, s)`; `characterInducingMultiplier_add` is the same identity
  after multiplying by the product of block characters.
- `smooth_toFun`: `h_t` is smooth.
- `toFun_iwasawa`: `h_t(u a k) = ∏_i |det a_i|_F^{t_i}`.
- `apply_mul_left_unipotent`, `apply_mul_left_levi`, `apply_mul_compact`, `apply_compact`:
  `h_t(u g) = h_t(g)` for `u ∈ U`; `h_t(a g) = (∏_i |det a_i|_F^{t_i}) h_t(g)` for `a ∈ M`;
  `h_t(g k) = h_t(g)` and `h_t(k) = 1` for `k ∈ K`.
- `flat_mem_inducedKFinite`: suppose the blocks `π_i` are given by characters
  `χ_i : GL_{N_i}(F) → ℂˣ`: every `K`-finite `v ∈ π_i` satisfies `v(g) = χ_i(g) v(1)`, and
  `χ_i ∈ π_i`. Then `h_t f` lies in `I(π, s + t)` (`inducedKFinite π (s + t)`) for every
  `K`-finite `f ∈ I(π, s)`.
- `compactRestriction_flat`: under the same hypotheses, `h_t f` and `f` have the same compact
  picture (`compactRestriction` of the module `Archimedean.Basic`).

## Proof as implemented

- `toFun_iwasawa`: `exp(∑_i t_i log x_i) = ∏_i exp(t_i log x_i) = ∏_i x_i^{t_i}` for `x_i > 0`
  (`Complex.exp_sum`, `Complex.cpow_def_of_ne_zero`, `Complex.ofReal_log`).
- The translation rules write `g = u a k` (`exists_unipotent_mul_levi_mul_compact` of the module
  `Archimedean.UnipotentLeviCompact`) and use `toFun_iwasawa` twice. For a Levi element `b`,
  `b u a k = (b u b⁻¹)(b a) k` with `b u b⁻¹ ∈ U` (`levi_conj_mem_unipotentSubgroup`).
- `flat_mem_inducedKFinite` applies `mem_inducedKFinite_of_character_covariance` of the module
  `Archimedean.CharacterBlockInduction`. Its three hypotheses are:
  - smoothness: `h_t f` is the product of two smooth functions;
  - covariance: left `U`-invariance and the `M`-covariance with multiplier
    `characterInducingMultiplier χ (s + t)`, from the translation rules,
    `inducedKFinite_character_covariance` and `characterInducingMultiplier_add`;
  - `K`-finiteness: since `h_t` is right `K`-invariant, the span of right `K`-translates of `h_t f`
    is contained in the image of the span of right `K`-translates of `f` under multiplication by
    `h_t`, which is finite-dimensional.
- `compactRestriction_flat`: at `k ∈ K` and `a ∈ M`, `h_t(a k) = ∏_i |det a_i|_F^{t_i}` cancels
  the extra factor of the inducing character of `I(π, s + t)`.
