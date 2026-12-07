# Nonvanishing of the complex singleton intertwining integrals

## Statements

Let `π : Blocks ℂ (singletons n)` be blocks of size one over `ℂ`, and let `d : Fin n → ComplexCharacterData` be complex character data with characters `χ_k = complexSingletonChar d k`, weights `w_k = (d k).weight` and exponents `e_k = (d k).exponent`. Assume the character-model hypotheses:

- `hχ`: every compact-finite vector `v` of `π_k` satisfies `v(g) = χ_k(g) v(1)`;
- `hχmem`: the function `g ↦ χ_k(g)` lies in the space of `π_k`.

**`complex_singleton_intertwiningIntegral_ne_zero`.** Fix an additive Haar measure `μ` on `ℂ`, a permutation `σ` of the blocks, a parameter `s : Fin n → ℂ`, and a map `A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)`. If `IsIntertwiningIntegral μ σ π s A` holds, then `A ≠ 0`. That hypothesis says that for every compact-finite `f` and every `g`, the integral `∫ f(w_σ⁻¹ n(x) g) dx` converges absolutely and equals `(A f)(g)`. No other condition on `s` is assumed: wherever the defining integral converges, the operator it defines is nonzero.

**`exists_complex_singleton_presentation_regular_ne_zero`.** Assume in addition `hadm`: the `(𝔤, K)`-module `(π k).gkRep` of every block is admissible. Then for every `σ` there is a meromorphic family `P` with:

- `IsUnnormalizedPresentation μ σ π P`;
- for every `s` with `Re(s_i − s_j + e_i − e_j) > 0` on all inversions `(i, j) ∈ permutationInversions n σ`, `P` is regular at `s` and `P.value s ≠ 0`.

The family is the strict-cone presentation `exists_complex_singleton_strictConePresentation` of `SingletonStrictCone`. That module also shows it is an unnormalized presentation (`IsStrictConePresentation.isUnnormalizedPresentation`). On the cone its value satisfies the defining integral, so the first theorem applies.

**`ae_eq_zero_of_integral_mul_polynomial_eq_zero`.** Let `K` be a compact Hausdorff pseudo-metrizable space and `Y` a Polish space with its Borel σ-algebra (`[BorelSpace Y]`). Let `ρ` be a measure on `Y`, `H : Y → ℂ` integrable, `Ψ : Y → K` continuous and injective, and `c : ι → C(K, ℝ)` a family of coordinates separating the points of `K`. If `∫ H(y) P(c(Ψ y)) dρ = 0` for every complex polynomial `P` in the coordinates, then `H = 0` `ρ`-almost everywhere. Unlike `measure_eq_zero_of_integral_mul_polynomial_eq_zero` (from `CompactPictureNonvanishing`), `H` may have zeros.

The module also proves the following, in the namespace `ComplexCompactPicture`. Write `κ̂ = ComplexPrincipalSeriesExtension.phaseOrthPart : GL_n(ℂ) → U(n)` for the unitary Iwasawa factor.

- `ComplexPrincipalSeriesExtension.continuous_phaseOrthPart`: `κ̂` is continuous. Its entries are the coordinates `ComplexGramFormula.hatCoord` of `g` and `ḡ`, which are continuous by `ComplexMatrixCoefficientAnalytic.continuousAt_hatCoord` and `ComplexMatrixCoefficientAnalytic.gram_conj_re_pos`.
- `isUpperTriangular_inv`: the inverse of an invertible upper triangular complex matrix is upper triangular.
- `isUpperTriangular_mul_inv_phaseOrthPart`: `g κ̂(g)⁻¹` is upper triangular. Write `g = a u k` with `ComplexDuality.exists_diagonalUnits_mul_upperUnipotent_mul_unitary` (from `ComplexDuality.GramWeight`); then `κ̂(g) = phaseMatrix(a) k` by `phaseOrthPart_iwasawa`, so `g κ̂(g)⁻¹ = a u phaseMatrix(a)⁻¹`.
- `rowGram κ (i, j, k) = κ_{ij} conj(κ_{ik})` for `κ ∈ U(n)`; it is continuous (`continuous_entry`, `continuous_rowGram`) and has compact range (`compactSpace_range_rowGram`).
- `phaseMatrix_mul_apply`: `(phaseMatrix(a) κ)_{ij} = phaseUnit(a_i) κ_{ij}`, with `phaseMatrix` from `ComplexPrincipalSeriesExtension` and `phaseUnit` from `ComplexGramFormula`. Hence `rowGram_phaseMatrix_mul`: `rowGram` is invariant under left multiplication by `phaseMatrix(a)`.
- `exists_entry_ne_zero`: every row of a unitary matrix has a nonzero entry.
- `isUpperTriangular_mul_star_of_rowGram_eq`: if `rowGram κ = rowGram κ'`, then `κ' κ*` is upper triangular. Indeed, row `i` of `κ'` is a scalar `t_i` times row `i` of `κ`, so `(κ' κ*)_{ij} = t_i δ_{ij}`.
- `coordinate (ijk, b)`: the real part (`b = false`) or imaginary part (`b = true`) of the `ijk` entry, a continuous real function on `Set.range rowGram`. `coordinate_separates`: these coordinates separate points.
- `compactPoint B σ x = rowGram(κ̂(w_σ⁻¹ n(x))) ∈ Set.range rowGram`, for any block shape `B` of `N`, any permutation `σ` of its blocks and inversion coordinates `x`. `continuous_weylInv_mul_inversionRadical`: the cell map `x ↦ w_σ⁻¹ n(x)` is continuous, by `continuous_inversionIntegralArgument` (from `SingletonSphericalIntegral`) at `g = 1`. Hence `continuous_compactPoint`: `compactPoint B σ` is continuous.
- `compactPoint_injective`: it is injective. Write `g = w_σ⁻¹ n(x)` and `g' = w_σ⁻¹ n(x')` and suppose the images agree. Then `g g'⁻¹ = (g κ̂(g)⁻¹)(κ̂(g) κ̂(g')*)(g' κ̂(g')⁻¹)⁻¹`. All three factors are upper triangular by the previous items, so `eq_of_isUpperTriangular_weyl_inversionRadical` (from `InversionBruhatUniqueness`) gives `x = x'`.
- `rowPhaseMonomial w c κ = ∏_l κ_{l,c(l)}^{w_l⁺} conj(κ_{l,c(l)})^{w_l⁻}` for `w : Fin n → ℤ` and `c : Fin n → Fin n`, where `w_l⁺ = (w_l).toNat` and `w_l⁻ = (−w_l).toNat`. It is continuous and translate-finite (`ComplexJacquetNonvanishing.IsTranslateFinite`: its right translates by `U(n)` span a finite-dimensional space). `rowPhaseMonomial_phaseMatrix`: it is multiplied by `∏_l phaseUnit(a_l)^{w_l}` under left multiplication by `phaseMatrix(a)`.
- `exists_rowPhaseMonomial_ne_zero`: at each `κ`, choosing a nonzero entry in each row gives a nonvanishing monomial. `exists_pos_le_sum_norm_rowPhaseMonomial`: by compactness of `U(n)` there is `δ > 0` with `δ ≤ ∑_c ‖rowPhaseMonomial w c κ‖` for all `κ`.
- `isTranslateFinite_congr`: translate-finiteness transfers along pointwise equality. `isTranslateFinite_coordinate`: each coordinate of `rowGram`, as a function on `U(n)`, is translate-finite (it is a linear combination of `κ_{ij} conj(κ_{ik})` and its conjugate).
- `gramPolynomial P κ`: the complex polynomial `P` in the variables `coordinate i` evaluated at `rowGram κ`. It is continuous, translate-finite (by induction on `P`), and invariant under left multiplication by `phaseMatrix(a)` (`gramPolynomial_phaseMatrix`).

## Proof of the nonvanishing

The module proves, as private lemmas, how the twisted character `singletonTwistedCharacter (complexSingletonChar d) s` evaluates. For `a ∈ ℂˣ` its `l`-th component is `(|a|²)^{s_l} (a/|a|)^{w_l} |a|^{2e_l}`. On a phase `phaseUnit z` it is `phaseUnit(z)^{w_l}`. Each value is its value on the phase of `z` times `(|z|²)^{e_l + s_l}`.

Put `s' = GramFormula.shiftedExponent n (k ↦ e_k + s_k)`, `G(x) = w_σ⁻¹ n(x)`, and `ν` = product of copies of `μ` on the inversion coordinates.

1. **Test vectors.** Let `φ : U(n) → ℂ` be continuous and translate-finite with `φ(phaseMatrix(a) κ) = ∏_l phaseUnit(a_l)^{w_l} φ(κ)`. By `inducedKFinite_singletons_eq_principalSeries` (from `SingletonPrincipalSeries`), `ComplexPrincipalSeriesExtension.extension_mem_kFiniteFunctions` and `ComplexJacquetNonvanishing.principalSeriesCharacter_phase`, `extension s' φ` is a compact-finite vector of `I(π, s)`. This applies to `φ = rowPhaseMonomial w c` and to `φ = rowPhaseMonomial w c · gramPolynomial P`.
2. **Factorization.** By the definition of `ComplexPrincipalSeriesExtension.extension`, `extension s' φ g = W(g) · φ(κ̂(g))` with `W = extension s' 1`.
3. **`W` has no zeros.** By `extension_iwasawa`, `W(a u k) = ∏_l (|a_l|²)^{s'_l} ≠ 0`.
4. **`W` is integrable along the cell.** The function `x ↦ W(G x)` is continuous (`ComplexPrincipalSeriesExtension.contMDiff_extension`). By step 2 and the bound `δ`, it is dominated by `δ⁻¹ ∑_c |extension s' (rowPhaseMonomial w c)(G x)|`. Each summand is integrable by the convergence part of `IsIntertwiningIntegral` at `g = 1`.
5. **Contradiction.** Suppose `A = 0`. Fix `c` and put `H_c(x) = W(G x) · rowPhaseMonomial w c (κ̂(G x))`, integrable as a bounded multiple of `W ∘ G`. By steps 1 and 2, the defining integral of `A` at `g = 1` gives `∫ H_c · gramPolynomial P (κ̂ ∘ G) dν = 0` for every polynomial `P`. Apply `ae_eq_zero_of_integral_mul_polynomial_eq_zero` with:
   - `Y` = the inversion coordinates `ℂ^{inv(σ)}`, a Polish space, and `ρ = ν`;
   - `K = Set.range rowGram` and `Ψ = compactPoint (singletons n) σ`;
   - the coordinates `coordinate`.

   It gives `H_c = 0` `ν`-almost everywhere, for each of the finitely many `c`. Since `W` has no zeros, almost every `x` has `rowPhaseMonomial w c (κ̂(G x)) = 0` for all `c`, contradicting `δ > 0`. Hence `ν = 0`, which is impossible: `ν` is a product of Haar measures and gives positive mass to the nonempty open set `univ`.

## Source

Mœglin and Waldspurger define the operators `M(σ, π, ·)` and their normalizations in §I.1, p. 607. On pp. 608–609 they invoke holomorphy and nonvanishing of the normalized operators for tempered blocks on the closed inversion cone. The result here is a derived input for blocks of size one over `ℂ`. The article neither states it nor follows this compact-picture argument. [Mœglin–Waldspurger, Le spectre résiduel de GL(n), Ann. Sci. ÉNS 22 (1989), §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)
