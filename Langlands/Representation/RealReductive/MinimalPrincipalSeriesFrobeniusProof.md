# Frobenius reciprocity for a minimal principal series: proof

`Langlands.RealReductive.minimalPrincipalSeriesFrobenius` proves
`MinimalPrincipalSeriesFrobeniusStatement` (module `MinimalPrincipalSeriesFrobeniusStatement`).
The setting is a linear real reductive group `G` with maximal compact subgroup `K`, a minimal
parabolic pair `P = M A N` with `𝔞 = P.splitPart` and `𝔫 = P.nilradical`, and minimal principal
series data `d = (σ, ν)`. Let `X` be a `(𝔤_ℂ, K)`-module and `S : X → σ` a linear map that

- kills `(1 ⊗ Y) x` for `Y ∈ 𝔫` (hypothesis `hN`),
- intertwines `M ∩ K` with `σ` (hypothesis `hM`),
- turns `1 ⊗ H`, `H ∈ 𝔞`, into multiplication by `(ν + ρ)(H)` (hypothesis `hA`).

The theorem gives, for each witness `W` of `d.HarishChandraModule`, an intertwiner `T` from `X` to
its Harish-Chandra module such that `T x` is represented almost everywhere on `K` by
`k ↦ S(k⁻¹ x)`.

This is the direction `S ↦ S~` of Wallach, *Real Reductive Groups I* (1988), Lemma 3.8.2,
printed pp. 97–98. Wallach checks the Lie action on `S~(v)(k) = S(k v)` with
`𝔤 = 𝔨 + 𝔞 + 𝔫`. The Lean proof follows the same idea in the left-translation convention of
`P.normalizedInductionRep`, and it differentiates through the Iwasawa factorization of a
one-parameter subgroup (module `MinimalIwasawaCurve`).

## Declarations

- `hasDerivAt_of_forall_linearMap_comp`: a curve in a finite-dimensional complex normed space has
  derivative `f'` when all its linear coordinates have the corresponding derivatives.
- `ParabolicPair.frobeniusFunction X S`: the linear map from `X` to `C(K, σ)` sending `x` to
  `k ↦ S(k⁻¹ x)`. It is continuous in `k` because `k ↦ ℓ(k x)` is continuous for every linear
  form `ℓ` (the continuity condition in `X.compatible`) and `σ` is finite-dimensional.
- `ParabolicPair.isCompactCovariant_frobeniusFunction`: this function is covariant for `K ∩ M`,
  by `hM`.
- `ParabolicPair.hasDerivAt_compactExtension_frobeniusFunction_compact` and
  `ParabolicPair.hasDerivAt_compactExtension_frobeniusFunction`: let `F_x` be the extension of
  `k ↦ S(k⁻¹ x)` to `G` (`P.compactExtension σ ν`). For `Y ∈ 𝔤` and every `h ∈ G`,
  `t ↦ F_x(exp(t Y)⁻¹ h)` has derivative `F_{Y x}(h)` at `t = 0`, where `Y x = (1 ⊗ Y) x`.
- `ParabolicPair.compactTranslate_frobeniusFunction`: translation by `k ∈ K` of the function of
  `x` is the function of `k x`.
- `ParabolicPair.frobeniusVector X S ν hM`: the linear map `x ↦ T x` into
  `P.normalizedInductionSpace σ ν`, where `T x` is the class in `L²(K, σ)` of `k ↦ S(k⁻¹ x)`
  (`ParabolicPair.compactPictureVector`, module `InductionContinuousVectors`).
- `ParabolicPair.normalizedInductionRep_frobeniusVector`: `T (k x) = π(k) (T x)` for `k ∈ K`.
- `ParabolicPair.hasLieDerivativeFrechet_frobeniusVector`: `T (Y x)` is the Lie derivative of
  `T x` along `Y ∈ 𝔤`.
- `minimalPrincipalSeriesFrobenius`: the theorem.

## Proof of the derivative formula

**At a point `k ∈ K`.** Put `W = Ad(k⁻¹)(-Y)`, so that `exp(t Y)⁻¹ k = k exp(t W)`. The Iwasawa
curve of `W` (`ParabolicPair.exists_iwasawaCurve`) writes `W = Z + H + N` with `Z ∈ 𝔨`,
`H ∈ 𝔞`, `N ∈ 𝔫`. For `t` near `0` it gives `exp(t W) = κ(t) exp(H(t)) η(t)` with `κ(t) ∈ K`
and `η(t) ∈ N`. The covariance of `F_x` under `M A N` (`ParabolicPair.compactExtension_eq`,
`ParabolicPair.inducingRep_inv_mul_exp_mul`) gives, for `t` near `0`,

`F_x(exp(t Y)⁻¹ k) = e^{-(ν + ρ)(H(t))} S(κ(t)⁻¹ k⁻¹ x)`.

The scalar factor has derivative `-(ν + ρ)(H)` at `0`. The vector factor has derivative
`S((1 ⊗ (-Z)) k⁻¹ x)`, by the differentiability condition in `X.compatible` along the tangent
curve `κ(t)⁻¹` of `K`, applied to the linear coordinates of `σ`. So the derivative is
`S(-(1 ⊗ Z) y) - (ν + ρ)(H) S(y)` with `y = k⁻¹ x`. On the other side,
`k⁻¹ (1 ⊗ Y) x = (1 ⊗ Ad(k⁻¹) Y) y = -(1 ⊗ (Z + H + N)) y` (the compatibility of the
`K`-action with the adjoint action in `X.compatible`). By `hA` and `hN`,
`S(k⁻¹ (1 ⊗ Y) x) = S(-(1 ⊗ Z) y) - (ν + ρ)(H) S(y)`, which is the same vector.

**At a general point `h ∈ G`.** Write `h = k s` with `k = P.compactPart h ∈ K` and
`s = P.inducingPart h` in the inducing subgroup. Then `F_x(exp(t Y)⁻¹ h)` is the image of
`F_x(exp(t Y)⁻¹ k)` under the continuous linear map `P.inducingRep σ ν s⁻¹`
(`ParabolicPair.compactExtension_mul`). So its derivative is the image of `F_{Y x}(k)`, which is
`F_{Y x}(h)`.

## Proof of the theorem

The Lie derivative formula follows from the derivative formula by
`ParabolicPair.hasLieDerivativeFrechet_compactPictureVector`. The `K`-equivariance follows from
`ParabolicPair.normalizedInductionRep_compactPictureVector` and
`ParabolicPair.compactTranslate_frobeniusFunction`. With `π = d.frechetRepresentation`:

1. The range of `T` consists of smooth vectors: along every `Y ∈ 𝔤`, each `T x` has the Lie
   derivative `T (Y x)`, which again lies in the range of `T`, and a subspace with this property
   consists of smooth vectors (`le_smoothVectorsFrechet`).
2. Each `T x` is `K`-finite (`Langlands.Archimedean.mem_kFiniteVectors_iff`). The span of its
   `K`-translates is the image under `T` of the span of the `K`-translates of `x`, which is
   finite-dimensional because `X` is a `(𝔤_ℂ, K)`-module.
3. Hence `T` takes values in the Harish-Chandra space `harishChandraSpace R π`, the carrier of the
   witness `W`. It intertwines `K` because the `K`-action of `W` is the restriction of `π`. It
   intertwines `1 ⊗ Y` because the `𝔤`-action of `W` is the Lie derivative. The action of a
   general `Z ∈ 𝔤_ℂ = ℂ ⊗ 𝔤` follows by complex linearity (`z ⊗ Y = z • (1 ⊗ Y)`) and additivity,
   by induction on `Z`.
4. The almost-everywhere formula is `ParabolicPair.coeFn_compactPictureVector`.
