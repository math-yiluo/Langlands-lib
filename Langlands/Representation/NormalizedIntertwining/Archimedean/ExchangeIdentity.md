# Derivatives along the compact block Levi under the intertwining integral

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity`.

Let `F` be `ℝ` or `ℂ` with its Borel σ-algebra, `μ` an additive Haar measure on `F`, `B` a block
shape of `N` and `σ` a permutation of its blocks. Write `w = weylRepresentative F B σ` and
`n(x) = inversionRadical F B σ x` for `x` in the coordinates `InversionCoordinates B σ → F` of
`N_σ`. The coordinates carry the product measure `dx` of `μ`. For a function `f` on `GL_N(F)`,
write

`T f(h) = ∫_x f(w⁻¹ n(x) h) dx`

for its intertwining integral. Let `K_M = compactLevi F B` be the compact block Levi. A direction
of `K_M` (`compactLeviDirections B`) is a block-diagonal embedding of a skew-Hermitian matrix of
one block. `R(D)` is the iterated right derivative along a word `D`, `R(h)` is right translation,
and `G_D = leviSupMajorant F B D f` is the block Levi majorant
`G_D(h) = sup_{y ∈ K_M} |R(D)(R(h) f)(y)|` (module `RightDerivativeCalculus`).

The identity of this module moves derivatives along `K_M` through the intertwining integral. On
the left they act on the integrand, on the right on `T f`, transported by conjugation with `w`.
For `D = []` it is the change of variables of the module `LeviConjugationMeasure`. The induction
on `D` differentiates under the integral sign along exponential curves of `K_M`. The block Levi
majorants provide the integrable dominating functions.

## Main statements

- `continuous_inversionRadical B σ`: `x ↦ n(x)` is continuous. It is read through the Library's
  inversion coordinates (`inversionRadical_eq_inversionCoordinates_symm` of the module
  `TransferCombinatorics`), which form a homeomorphism.
- `conj_expCurve w X t`: `w exp(tX) w⁻¹ = exp(t · w X w⁻¹)` for the curves `expCurve F X t` of
  the module `LeviCurve`.
- `integral_iteratedRightDerivative_rightTranslation μ B σ hf hT hint`. Hypotheses: `f` is
  smooth, `T f` is smooth, and for every word `D'` of length at most `L` in the directions of
  `K_M` and every `g`, the function `x ↦ G_{D'}(w⁻¹ n(x) g)` is integrable. Then for every word
  `D` of length at most `L` in the directions of `K_M`, every `g` and every `y ∈ K_M`,

  `∫_x R(D)(R(w⁻¹ n(x) g) f)(y) dx = R(w D w⁻¹)(R(g) T f)(w y w⁻¹)`,

  where `w D w⁻¹` is the word of conjugated letters `w X w⁻¹`.

## Proofs

`conj_expCurve` is the Mathlib identity `exp(U A U⁻¹) = U exp(A) U⁻¹` (`Matrix.exp_units_conj`)
applied to `A = tX`.

`integral_iteratedRightDerivative_rightTranslation` is proved by induction on `D`, for all
`y ∈ K_M` at once.

- `D = []`: the left side is `∫_x f(y w⁻¹ n(x) g) dx`. By `integral_compactLevi_mul` (module
  `LeviConjugationMeasure`) it equals `∫_x f(w⁻¹ n(x) (w y w⁻¹) g) dx = T f(w y w⁻¹ g)`.
- `D = X :: D₀`: put `ψ_x = R(w⁻¹ n(x) g) f`, `X' = w X w⁻¹`, and
  `Φ = R(w D₀ w⁻¹)(R(g) T f)`. Since `y exp(tX) ∈ K_M` (`mul_expCurve_mem_compactLevi`), the
  induction hypothesis and `conj_expCurve` give, for every real `t`,

  `∫_x R(D₀) ψ_x (y exp(tX)) dx = Φ(w y w⁻¹ · exp(tX'))`.

  Differentiate both sides at `t = 0`.
  - Right side: by `hasDerivAt_apply_mul_expCurve`, the derivative is `R(X') Φ (w y w⁻¹)`, which
    is the right side of the claim for `D`. Here `Φ` is smooth because `T f` is.
  - Left side: Mathlib's `hasDerivAt_integral_of_dominated_loc_of_deriv_le` gives the derivative
    `∫_x R(X :: D₀) ψ_x (y) dx`. The integrand at `t` has derivative
    `R(X :: D₀) ψ_x (y exp(tX))` (`hasDerivAt_apply_mul_expCurve`). This derivative is bounded
    by `G_{X :: D₀}(w⁻¹ n(x) g)` uniformly in `t`, since `y exp(tX) ∈ K_M`
    (`norm_le_leviSupMajorant`), and the integrand at `t = 0` is bounded by
    `G_{D₀}(w⁻¹ n(x) g)`. Both majorants are integrable by hypothesis. All integrands are
    continuous in `x` (`continuous_iteratedRightDerivative_rightTranslation` and
    `continuous_inversionRadical`), hence measurable.

  Uniqueness of derivatives gives the claim.
