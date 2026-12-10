# Continuous vectors of the normalized induced representation

Let `P` be a parabolic pair of a linear real reductive group `G` with maximal compact subgroup
`K`, let `σ` be a Hilbert representation of `M = P.zeroLeviSubgroup` and `ν ∈ P.ComplexDual`. The
normalized induced representation `P.normalizedInductionRep σ ν` acts on the closed subspace
`P.normalizedInductionSpace σ ν` of `L²(K, σ.Space)` (compact picture). A continuous function
`ψ : K → σ.Space` that is covariant for `K ∩ M`, `ψ(k m) = σ(m)⁻¹ ψ(k)`
(`ParabolicPair.IsCompactCovariant`), has a class in this subspace
(`ParabolicPair.toLp_mem_normalizedInductionSpace`, module `InductionSmoothing`). It also has an
extension `F₀ = P.compactExtension σ ν ψ` to `G` with the covariance of the induced picture
(module `InductionExtension`). This module expresses the action of `G` and the Lie derivatives on
such vectors through `F₀`. These are the formulas of the compact picture in Knapp,
*Representation Theory of Semisimple Groups* (1986), Ch. VII, §1, printed pp. 168–169, where `G`
acts on the induced picture by left translation.

## Results

- `ParabolicPair.exists_forall_norm_sub_compactExtension_le`: on every compact set `Q ⊆ G` and for
  every `ε > 0`, `F₀` is uniformly within `ε` of a smooth vector `F` of the induced picture
  (`P.normalizedInductionSmooth σ ν`).
- `ParabolicPair.compactPictureVector ν hψ`: the vector of `P.normalizedInductionSpace σ ν` given
  by `ψ`, its class in `L²(K, σ.Space)`. `ParabolicPair.coe_compactPictureVector` and
  `ParabolicPair.compactPictureVector_congr` unfold it. `ParabolicPair.coeFn_compactPictureVector`
  says that it is represented by `ψ` almost everywhere for the normalized Haar measure of `K`.
- `ParabolicPair.norm_toLp_maximalCompactHaar_le`: the `L²` norm on `K` of a continuous function
  is at most its sup norm, because `K` has total mass one.
- `ParabolicPair.norm_embed_sub_compactPictureVector_le`: the distance from a smooth vector to the
  vector of `ψ` is at most their sup distance on `K`.
- `ParabolicPair.compactTranslate ν g hψ`: the function `k ↦ F₀(g⁻¹ k)` on `K`. It is again
  continuous and covariant (`ParabolicPair.isCompactCovariant_compactTranslate`). For `g ∈ K` it
  is the translate `k ↦ ψ(g⁻¹ k)` (`ParabolicPair.compactTranslate_apply_compact`).
- `ParabolicPair.normalizedInductionRep_compactPictureVector`: `g` maps the vector of `ψ` to the
  vector of `compactTranslate ν g hψ`.
- `ParabolicPair.exists_forall_norm_smul_sub_compactExtension_le`: suppose that for every `h ∈ G`
  the curve `t ↦ F₀(exp(t Y)⁻¹ h)` has derivative `F₁(h)` at `t = 0`, where `F₁` is the extension
  of a second continuous covariant function `φ`. Then the difference quotients
  `t⁻¹ (F₀(exp(t Y)⁻¹ k) - F₀(k))` converge to `F₁(k)` uniformly in `k ∈ K`.
- `ParabolicPair.hasLieDerivativeFrechet_compactPictureVector`: under the same hypothesis, the
  vector of `φ` is the Lie derivative along `Y` of the vector of `ψ` in the normalized induced
  representation (`HasLieDerivativeFrechet`).

## Proofs

**Approximation.** This is the convolution argument of
`ParabolicPair.toLp_mem_normalizedInductionSpace`, with `K` replaced by `Q`. `F₀` is continuous,
so there is a neighbourhood `V` of `1` with `‖F₀(y⁻¹ x) - F₀(x)‖ < ε` for `y ∈ V` and `x ∈ Q`
(compactness of `Q`). A smooth bump function at `1` in the ambient matrix algebra, supported in
`V` and among the invertible elements, gives a nonnegative continuous compactly supported
function `κ` on `G`. Then `F(x) = c⁻¹ ∫ κ(y) F₀(y⁻¹ x) dy`, with `c = ∫ κ`, is smooth and
covariant, so it is a smooth vector of the induced picture. It satisfies
`‖F(x) - F₀(x)‖ ≤ ε` on `Q`.

**Translation.** Let `F` approximate `F₀` uniformly within `ε` on `K ∪ g⁻¹ K`. Then the vector
of `F` is within `ε` of the vector of `ψ`, and the vector of its left translate by `g` is within
`ε` of the vector of `compactTranslate ν g hψ`. The representation operator of `g` is bounded and
acts on smooth vectors by left translation (`ParabolicPair.normalizedInductionRep_embed`). So the
two sides of the formula are at distance at most `(‖π(g)‖ + 1) ε` for every `ε > 0`.

**Lie derivatives.** By the covariance of the curve under `exp(s Y)`, the derivative of
`t ↦ F₀(exp(t Y)⁻¹ k)` at any time `s` is `F₁(exp(s Y)⁻¹ k)`. By the uniform continuity of `F₁`
along `s ↦ exp(s Y)⁻¹` on the compact set `K`, there is `δ > 0` with
`‖F₁(exp(s Y)⁻¹ k) - F₁(k)‖ ≤ ε` for `|s| < δ` and `k ∈ K`. The mean value inequality, applied to
`s ↦ F₀(exp(s Y)⁻¹ k) - s F₁(k)` on `(-δ, δ)`, bounds the difference quotient at `t` minus
`F₁(k)` by `ε`. By the translation formula, the difference quotient of the vector of `ψ` is the
vector of the continuous function `t⁻¹ (compactTranslate ν (exp(t Y)) hψ - ψ)`. Its `L²` distance
to the vector of `φ` is at most the sup distance on `K`, hence at most `ε`.
