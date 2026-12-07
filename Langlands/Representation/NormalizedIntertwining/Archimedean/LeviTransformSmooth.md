# Smoothness of the Levi product transform

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformSmooth`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field), `B` a block shape of `N` with blocks of sizes
`N_i`, and `K_M = ∏_i K_{N_i}` the product of the unitary groups `K_n = unitaryCompact F n`
(`O(n)` or `U(n)`), embedded block diagonally in `GL_N(F)` by `B.leviEmbedding F`. Each `K_n`
carries a measurable structure that is its Borel σ-algebra. For data `D i j` (words of matrices),
`c i j ∈ ℂ` and measures `ν i j` on `K_{N_i}`, write `Q = leviDistributionTransform B D c ν` for
the Levi product transform

`Q f(g) = ∑_j (∏_i c_i(j_i)) ∫_{K_M} (R(D_j) R(g) f)(k) d(⊗_i ν_i(j_i))(k)`,

where `D_j = leviWord B (D · j_·)` and `R(g) f = f(· g)`.

## Main statements

- `groupDirectionalValue_eq_rightDerivative X f`: the invariant derivative
  `Langlands.Geometry.Manifold.groupDirectionalValue` of the Library's theory of parametric
  integrals on Lie groups is, for `GL_N(F)` with its matrix model, the right derivative
  `rightDerivative (matrixModel F N) X f`. This holds by definition.
- `leviIntegral_smooth B ν hν Xs hf`: for finite measures `ν i` on `K_{N_i}`, a word `Xs` and a
  smooth `f`, the function `g ↦ ∫_{K_M} (R(Xs) R(g) f)(k) d(⊗_i ν_i)(k)` is smooth, and its right
  derivative along `X` is `g ↦ ∫_{K_M} (R(Xs) R(g) R(X) f)(k) d(⊗_i ν_i)(k)`.
- `leviDistributionTransform_smooth B D c ν hν hf`: if every `ν i j` is finite and `f` is
  smooth, then `Q f` is smooth and `R(X) Q f = Q R(X) f` for every matrix `X`.

No hypothesis on the letters of the words is needed here.

## Origin

This is differentiation under the integral sign for an integral over a compact group with a
continuous integrand: the standard argument that convolution with a compactly supported
distribution maps smooth functions to smooth functions and commutes with the left-invariant
differential operators acting by right derivatives.

## Proof

`leviIntegral_smooth` applies the Library theorem
`Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives` (module
`Langlands.Geometry.Manifold.SmoothGroupParametricIntegral`) to the family of functions

`Φ_a(x)(g) = (R(Xs) R(g) R(a) f)(k_x)`,

indexed by words `a` and points `x ∈ K_M` (with `k_x` the embedded point), with index transition
`X, a ↦ X :: a`, so that `R(X) R(a) f = R(X :: a) f`. Its hypotheses are checked as follows.

- Each `Φ_a(x)` is smooth in `g` (`contMDiff_iteratedRightDerivative_translate`, module
  `TranslateDerivativeExchange`), since `R(a) f` is smooth.
- The right derivative of `Φ_a(x)` along `X` is `Φ_{X::a}(x)`: this is the exchange identity
  `R(X)_g (R(Xs) R(g) h)(y) = (R(Xs) R(g) R(X) h)(y)` of `translateDerivative_exchange`.
- Measurability in `x` follows from integrability (`integrable_leviIntegrand`, module
  `LeviTransformFlat`).
- Local domination: the function `(g, x) ↦ Φ_a(x)(g)` is jointly continuous
  (`continuous_iteratedRightDerivative_rightTranslation`, module `RightDerivativeCalculus`, and
  continuity of the embedding of `K_M`). For `g₀` fixed, `x ↦ |Φ_a(x)(g₀)|` is bounded by some
  `C` on the compact space `K_M`, and by the tube lemma
  (`IsCompact.eventually_forall_of_forall_eventually`) the bound `|Φ_a(x)(g)| < C + 1` holds for
  all `x ∈ K_M` and all `g` in a neighbourhood of `g₀`. The constant `C + 1` is integrable for the
  finite product measure.

The theorem then gives smoothness of the integral and the formula for its right derivatives; the
statement is its case `a = []`.

`leviDistributionTransform_smooth` writes `Q f` as the finite sum `∑_j (∏_i c_i(j_i)) • I_j(f)`
of constant multiples of such integrals, and uses that smoothness is preserved by constant
multiples and finite sums, and that the right derivative is additive on finite sums of smooth
functions (`rightDerivative_finsetSum`, module `PrincipalSeriesKPicture`) and commutes with
constant multiples (`rightDerivative_smul`, Library module `PrincipalSeriesStability`).
