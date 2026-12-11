# Shifting the exponent of a principal series by multiplication with translation-stable functions

Let `d : MinimalPrincipalSeriesData P` be the data of a minimal principal series of a linear real
reductive group `R` (a finite-dimensional representation `σ = d.inducing` of `M` and an exponent
`ν = d.exponent`), and let `μ ∈ P.ComplexDual`. Let `E` be a finite-dimensional space of complex
functions on `G` that is a translation space (`IsTranslationSpace E`, module
`FiniteTranslationRepresentation`), all of whose members are right covariant with exponent `μ`:
`f(x s) = e^{μ(H(s))} f(x)` for `s ∈ Z_G(A) N` (`ParabolicPair.IsRightCovariant`, module
`InductionMultiplication`). Write `f_v ∈ E` for the function with coordinates `v ∈ ℂⁿ`,
`n = dim E`, and `HC(σ, ν)` for the Harish-Chandra space of `d` (smooth `K`-finite vectors of
`P.normalizedInductionRep σ ν`).

This module constructs the shift map

`T : HC(σ, ν + μ) ⊗ ℂⁿ → HC(σ, ν)`,  `T(F ⊗ v) = f_v|_K · F`

and proves that `T` intertwines the actions of `K` and of `𝔤_ℂ`, with `ℂⁿ` carrying the translation
representation of `K` and the derivative action of `𝔤_ℂ` (`IsTranslationSpace.compactRep` and
`IsTranslationSpace.lieRep`). It also proves that `T` is surjective as soon as `E` contains a
function `w` with `w(1) = 1` that is fixed by the left translations by `K ∩ M`. This is the map
`T(f ⊗ v)(g) = f(g) y(g v)` of the proof of Proposition 5.5.5 of Wallach, *Real Reductive Groups
I* (1988), printed p. 155. There the coefficients `g ↦ y(g v)` of a finite-dimensional
`(𝔤, K)`-module play the part of the functions in `E`.

## Results

### General lemmas

- `finiteDimensional_span_of_forall_eq_apply`: vectors of the form `f a b`, with `f` bilinear and
  `a`, `b` in finite-dimensional subspaces, span a finite-dimensional subspace (they lie in the
  image of the tensor product of the two subspaces).
- `hasLieDerivativeFrechet_iff_complex`: the difference quotient with real scalar `t⁻¹` may be
  written with the complex scalar `(t⁻¹ : ℂ)`.
- `tendsto_slope_linear_finDim`: the product rule for difference quotients for a linear map
  `B : ℂⁿ → (V₂ →L V₃)`, obtained from `tendsto_slope_bilinear` because `B` is automatically
  bounded on `ℂⁿ`.

### The multiplication operators and the shift map

- `MinimalPrincipalSeriesData.shift d μ`: the same `σ` with exponent `ν + μ`;
  `MinimalPrincipalSeriesData.coe_lieAction_tmul` says that `c ⊗ X ∈ 𝔤_ℂ` acts on any
  Harish-Chandra module structure of a principal series as `c` times the derivative along `X`.
- `MinimalPrincipalSeriesData.restrictInvariant`: `f ↦ f|_K`, from `E` to the continuous functions
  on `K` right invariant under `K ∩ M`.
- `MinimalPrincipalSeriesData.shiftMul v`: the bounded operator `F ↦ f_v|_K · F` from the space of
  `P.normalizedInductionRep σ (ν + μ)` to that of `P.normalizedInductionRep σ ν`
  (`ParabolicPair.inductionMul`), linear in `v`.
- `MinimalPrincipalSeriesData.normalizedInductionRep_shiftMul`: `π_ν(g)(f_v F) = f_{g v}(π_{ν+μ}(g) F)`,
  where `g v` is the translation action on coordinates; this is
  `ParabolicPair.normalizedInductionRep_inductionMul` together with `coe_finCoord_symm_action`.
- `MinimalPrincipalSeriesData.hasLieDerivativeFrechet_shiftMul`: the product rule. If `v` has
  derivative `v'` along `X` and `F` has derivative `F'`, then `f_v F` has derivative
  `f_{v'} F + f_v F'`. By `normalizedInductionRep_shiftMul` the difference quotient of `f_v F` is
  that of `t ↦ shiftMul (exp(tX) v) (π_{ν+μ}(exp tX) F)`, and `tendsto_slope_linear_finDim`
  applies.
- `MinimalPrincipalSeriesData.shiftMul_mem_harishChandraSpace`: `f_v F` is a Harish-Chandra vector
  when `F` is. The `K`-translates of `f_v F` are products of the `K`-translates of `v` and of `F`
  by `normalizedInductionRep_shiftMul`, so they span a finite-dimensional space. A `K`-finite
  vector of an admissible representation is smooth (`kFiniteVectors_le_smoothVectorsFrechet`), and
  the induced representation is admissible (`ParabolicPair.isAdmissibleLC_normalizedInductionRep`,
  module `InductionCompactAdmissibility`).
- `MinimalPrincipalSeriesData.shiftMap`: `T(F ⊗ v) = f_v F` on `HC(σ, ν + μ) ⊗ ℂⁿ`
  (`coe_shiftMap_tmul`).
- `MinimalPrincipalSeriesData.shiftMap_compactAction`: for all Harish-Chandra module structures `Y`
  on `HC(σ, ν)` and `Y'` on `HC(σ, ν + μ)`, `T` carries the tensor product action
  `tensorKRepresentation Y'.compactAction compactRep` to the action of `K` in `Y`.
- `MinimalPrincipalSeriesData.lieDerivativeFrechet_shiftMul` and
  `MinimalPrincipalSeriesData.shiftMap_lieAction`: `T` carries
  `tensorLieAction Y'.lieAction lieRep` to the action of `𝔤_ℂ` in `Y`; on `c ⊗ X` both sides are
  `c` times the derivative along `X`, computed by the product rule.

### Surjectivity

Fix `w ∈ E` with `w(1) = 1` and `w(m⁻¹ ·) = w` for `m ∈ K ∩ M`.

- `MinimalPrincipalSeriesData.orbitCoeff w ℓ`: for a linear form `ℓ` on `E`, the function
  `ψ_ℓ(k) = ℓ(w(k⁻¹ ·))` on `K`; it is right invariant under `K ∩ M` because `w` is fixed by these
  translations. Its left translates are of the same form
  (`MinimalPrincipalSeriesData.compactLeftTranslate_orbitCoeff`).
- `MinimalPrincipalSeriesData.sum_mul_orbitCoeff`: with `f_i` the chosen basis of `E` and `ℓ_i`
  the coordinate forms, `Σ_i f_i(k) ψ_{ℓ_i}(k) = 1` on `K`. Indeed the sum is the value at `k` of
  `Σ_i ℓ_i(w(k⁻¹ ·)) f_i = w(k⁻¹ ·)`, which is `w(1) = 1`.
- `MinimalPrincipalSeriesData.inductionMul_orbitCoeff_mem`: multiplication by `ψ_ℓ` maps
  `HC(σ, ν)` into `HC(σ, ν + μ)`. The functions `ψ_ℓ` span a finite-dimensional space that contains
  their left translates, so the argument of `shiftMul_mem_harishChandraSpace` applies.
- `MinimalPrincipalSeriesData.shiftMap_surjective`: `T` is surjective, since
  `F = Σ_i f_i|_K · (ψ_{ℓ_i} F) = T(Σ_i ψ_{ℓ_i} F ⊗ e_i)` for every `F ∈ HC(σ, ν)`.

## Elaboration settings

The module raises `maxHeartbeats` and `synthInstance.maxHeartbeats`: the normed-space structure on
the bounded operators between the spaces of two induced representations is found only after a deep
instance search.
