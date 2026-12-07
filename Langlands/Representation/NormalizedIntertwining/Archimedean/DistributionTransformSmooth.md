# Smoothness and equivariance of the distribution transform

Let `F` be `ℝ` or `ℂ`, `K = unitaryCompact F N`, and let `T = distributionTransform F D c ν` be the transform of the module `PrincipalSeriesDistributionQuotient`:

`T f (g) = ∑ⱼ c_j ∫_K (R(D_j) R(g) f)(k) dν_j(k)`,

where `R(g)` is right translation, `R(D_j)` is the iterated right derivative along the word `D_j` of Lie algebra elements, and the `ν_j` are measures on `K` (with the Borel structure). This module shows that, when every `ν_j` is a finite measure, `T` preserves smooth functions and commutes with the right action of `GL_N(F)` and of its Lie algebra. These are the properties needed to show that `T` is a map of `(𝔤, K)`-modules on smooth vectors.

## Statements

- `continuous_translateDerivative`: for smooth `h` and a word `Xs`, the map `(y, k) ↦ (R(Xs) R(y) h)(k)` is jointly continuous. It is a restriction of the continuous map `Φ` provided by `translateDerivative_exchange` (module `TranslateDerivativeExchange`).
- `compactSpace_unitaryCompact'`: `K` is compact (`isCompact_unitaryCompact_set`).
- `integrable_distributionIntegrand`: for a finite measure `ν`, smooth `h` and fixed `g`, the function `k ↦ (R(Xs) R(g) h)(k)` is `ν`-integrable, being continuous on the compact space `K`.
- `integral_smooth`: for a finite measure `ν` and smooth `f`, the function `g ↦ ∫_K (R(Xs) R(g) f)(k) dν(k)` is smooth, and its right derivative along `X` is the same integral with `f` replaced by `R(X) f`.
- `distributionTransform_smooth`: if all `ν_j` are finite, then `T f` is smooth for smooth `f`, and `R(X) (T f) = T (R(X) f)` for every `X`.
- `iteratedRightDerivative_distributionTransform`: under the same hypotheses, `R(Xs) (T f) = T (R(Xs) f)` for every word `Xs`.
- `distributionTransform_rightTranslation`: `T (R(y) f) = R(y) (T f)` for every `y` and every function `f`, with no hypothesis on the measures.

## Proofs

`integral_smooth` applies `contMDiff_integral_of_dominated_invariantDerivatives` from `Langlands.Geometry.Manifold.SmoothGroupParametricIntegral`. That theorem differentiates a parametric integral over a family of integrands indexed by words `a`, here `Φ a x g = (R(Xs) R(g) R(a) f)(x)`. Its hypotheses are verified as follows.

- Each `g ↦ Φ a x g` is smooth (`contMDiff_iteratedRightDerivative_translate`).
- The right derivative in `g` along `X` of `Φ a x` is `Φ (X :: a) x`. This is the exchange identity of `translateDerivative_exchange`: a right derivative in the translation variable becomes a right derivative of the translated function.
- The integrands are strongly measurable (`integrable_distributionIntegrand`).
- Local domination: for a fixed `g₀`, the function `x ↦ ‖Φ a x g₀‖` is bounded by some `C` on the compact set `K`. Joint continuity and compactness (`IsCompact.eventually_forall_of_forall_eventually`) give a neighbourhood of `g₀` on which `‖Φ a x g‖ < C + 1` for all `x`. Constants are integrable for a finite measure.

The theorem is used for the empty word `a = []`.

`distributionTransform_smooth` writes `T f` as the finite sum `∑ⱼ c_j • I_j f` of the integrals of `integral_smooth`. It then uses `contMDiff_finsetSum` for smoothness, and `rightDerivative_finsetSum` and `rightDerivative_smul` to move `R(X)` inside the sum. `iteratedRightDerivative_distributionTransform` follows by induction on the word, applying `distributionTransform_smooth` to the smooth function `R(Xs) f` (`contMDiff_iteratedRightDerivative`).

`distributionTransform_rightTranslation`: `(R(y) T f)(g) = T f (g y)`, and `R(g) R(y) f = R(g y) f` because `f(x g y) = f(x (g y))`. So both sides are the same sum of integrals.
