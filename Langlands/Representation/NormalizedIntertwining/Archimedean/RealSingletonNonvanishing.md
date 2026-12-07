# Nonvanishing of the real singleton intertwining integrals

## Statements

Let `π : Blocks ℝ (singletons n)` be blocks of size one over `ℝ`, and let `d : Fin n → RealCharacterData` be real character data with characters `χ_k = realSingletonChar d k`, parities `p_k` and exponents `e_k`. Assume the character-model hypotheses:

- `hχ`: every compact-finite vector `v` of `π_k` satisfies `v(g) = χ_k(g) v(1)`;
- `hχmem`: the function `g ↦ χ_k(g)` lies in the space of `π_k`.

**`real_singleton_intertwiningIntegral_ne_zero`.** Fix an additive Haar measure `μ` on `ℝ`, a permutation `σ` of the blocks, a parameter `s : Fin n → ℂ`, and a map `A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)`. If `IsIntertwiningIntegral μ σ π s A` holds, then `A ≠ 0`. That hypothesis says that for every compact-finite `f` and every `g`, the integral `∫ f(w_σ⁻¹ n(x) g) dx` converges absolutely and equals `(A f)(g)`. No other condition on `s` is assumed: wherever the defining integral converges, the operator it defines is nonzero.

**`exists_real_singleton_presentation_regular_ne_zero`.** Assume in addition `hadm`: the `(𝔤, K)`-module `(π k).gkRep` of every block is admissible. Then for every `σ` there is a meromorphic family `P` with:

- `IsUnnormalizedPresentation μ σ π P`;
- for every `s` with `Re(s_i − s_j + e_i − e_j) > 0` on all inversions `(i, j)` of `σ`, `P` is regular at `s` and `P.value s ≠ 0`.

The family is the strict-cone presentation `exists_real_singleton_strictConePresentation` of `SingletonStrictCone`. That module also shows it is an unnormalized presentation (`IsStrictConePresentation.isUnnormalizedPresentation`). On the cone its value satisfies the defining integral, so the first theorem applies.

The module also proves the following, in the namespace `RealCompactPicture`, for any block shape `B` of `N` and any permutation `σ` of its blocks:

- `isUpperTriangular_inv`: the inverse of an invertible upper triangular real matrix is upper triangular.
- `compactPoint B σ (b, x) = diag(boolSign ∘ b) · κ̂(w_σ⁻¹ n(x)) ∈ O(N)`, where `b : Fin N → Bool` and `κ̂ = PrincipalSeriesExtension.signedOrthogonalPart`.
- `continuous_compactPoint`: this map is continuous. The first factor is locally constant on the discrete space `Fin N → Bool`. Continuity of the second factor comes from `RealCartanCompactSupport.continuous_signedOrthogonalPart` and `continuous_inversionRadical` (from `ExchangeIdentity`).
- `compactPoint_injective`: this map is injective. Suppose two points have equal images, and write `g = w_σ⁻¹ n(x)` and `g' = w_σ⁻¹ n(x')`. Then `g g'⁻¹ = (g κ̂(g)⁻¹)(diag(ε_b)⁻¹ diag(ε_{b'}))(g' κ̂(g')⁻¹)⁻¹`. This is upper triangular by `isUpperTriangular_mul_inv_signedOrthogonalPart` (from `RealSingletonCompactPicture`), so `eq_of_isUpperTriangular_weyl_inversionRadical` (from `InversionBruhatUniqueness`) gives `x = x'`. Cancelling `κ̂(g)` leaves `diag(ε_b) = diag(ε_{b'})`, and `boolSign_injective` gives `b = b'`.

## Proof of the nonvanishing

The module re-proves, as private lemmas, how the twisted character `singletonTwistedCharacter (realSingletonChar d) s` evaluates on signs and on absolute values. These are the same computations as in `RealSingletonStrictIntegral`.

Put `s' = shiftedExponent n (k ↦ e_k + s_k)`.

1. **Test vectors.** Let `P` have the sign parity of the twisted character. By `inducedKFinite_singletons_eq_principalSeries` (from `SingletonPrincipalSeries`) and `RealGramFunction.gramFunction_mem_kFiniteFunctions`, `gramFunction s' P` is a compact-finite vector of `I(π, s)`.
2. **Factorization.** By `gramFunction_eq_extension` and the definition of `PrincipalSeriesExtension.extension`, `gramFunction s' P g = W(g) · P(κ̂(g))` with `W = gramFunction s' 1`.
3. **`W` has no zeros.** With `b = g κ̂(g)⁻¹`, which is upper triangular with nonzero diagonal, `PrincipalSeriesExtension.extension_eq` gives `W(g) = ∏_l |b_{ll}|^{s'_l} ≠ 0`.
4. **`W` is integrable along the cell.** The function `x ↦ W(w_σ⁻¹ n(x))` is continuous. It is dominated by `∑_c |gramFunction s' (rowPolynomial p c)(w_σ⁻¹ n(x))|`, because of `one_le_sum_norm_orthogonalEval_rowPolynomial` (from `RealSingletonCompactPicture`) and `p_k ≤ 1`. Each summand is integrable by the convergence part of `IsIntertwiningIntegral`.
5. **Contradiction.** Suppose `A = 0`. The defining integral of `A` at `g = 1` gives `∫ gramFunction s' (signProjection p P)(w_σ⁻¹ n(x)) dx = 0` for every polynomial `P`. Take:
   - `Y = (Fin n → Bool) × ℝ^{inversion coordinates}`, a Polish space;
   - `ρ` = counting measure × product of copies of `μ`;
   - `H(b, x) = signCharacter p b · W(w_σ⁻¹ n(x))`, integrable and nowhere zero;
   - `Ψ = compactPoint (singletons n) σ`.

   Fubini, the finite sum over `b` and `orthogonalEval_signProjection` (from `RealSingletonCompactPicture`) turn the vanishing into `∫ H · P(Ψ) dρ = 0` for every polynomial `P` in the matrix entries. The entries `k ↦ k_{ij}` separate the points of `O(n)`. `O(n)` is compact (`compactSpace_orthogonal`, from `Langlands.Representation.Archimedean.OrthogonalFinitePolynomial`) and metrizable. So `measure_eq_zero_of_integral_mul_polynomial_eq_zero` (from `CompactPictureNonvanishing`) gives `ρ = 0`. But `ρ({b₀} × univ)` is the total mass of the product Haar measure, which is nonzero.

## Source

Mœglin and Waldspurger define the operators `M(σ, π, ·)` and their normalizations in §I.1, p. 607. On pp. 608–609 they invoke holomorphy and nonvanishing of the normalized operators for tempered blocks on the closed inversion cone. The result here is a derived input for blocks of size one. The article neither states it nor follows this compact-picture argument. [Mœglin–Waldspurger, Le spectre résiduel de GL(n), Ann. Sci. ÉNS 22 (1989), §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)
