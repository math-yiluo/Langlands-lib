# Flag Gram multipliers of block inductions

Throughout, `F` is a field with `[RCLike F]` (in practice `ℝ` or `ℂ`), `B : BlockShape N` is a block shape of `N`, and `P_B = B.parabolic F` is the standard block upper triangular parabolic of `GL_N(F)`. `K = unitaryCompact F N` is the unitary subgroup.

## Block Bruhat uniqueness

Let `σ` be a permutation of the blocks of `B`, `τ = B.blockPermutation σ⁻¹` the coordinate permutation it induces, and `t = titsLift F τ`, so that `w_σ = weylRepresentative F B σ = t`. The subgroup `inversionUnipotent F τ` (from `InversionUnipotentHaar`) consists of the upper unipotent `m` whose conjugate `P(τ⁻¹) m P(τ⁻¹)⁻¹` by the permutation matrix is lower unipotent.

- **`eq_one_of_mem_inversionUnipotent_of_mem_parabolic`.** If `m ∈ inversionUnipotent F τ` and `t⁻¹ m t ∈ P_B`, then `m = 1`.

  Proof. Write `t = P(τ) S` with the diagonal sign matrix `S = titsSign F τ`, which lies in `P_B` (`mem_parabolic_of_isUpperTriangular`, from `TriangularParabolic`). Then `L = P(τ)⁻¹ m P(τ) = S (t⁻¹ m t) S⁻¹` is lower unipotent and lies in `P_B`. Its entries are `L_{pq} = m_{τ p, τ q}` (`permutation_conjugate_entry`, from `Maps`). To show `L = 1`, take `p > q` and write `p`, `q` as the `y`-th and `y'`-th coordinates of the blocks `σ⁻¹ k` and `σ⁻¹ k'`. If `σ⁻¹ k < σ⁻¹ k'`, then `p < q` (`index_lt_index_of_block_lt`), which is impossible. If `k = k'`, then `τ` keeps the order inside the block (`blockPermutation_index`), so `τ p > τ q`; hence `m_{τ p, τ q} = 0` because `m` is upper unipotent. If `σ⁻¹ k > σ⁻¹ k'`, the entry is below the block diagonal and vanishes because `L ∈ P_B` (`mem_parabolic_iff`). So `L = 1` and `m = 1`.

- **`eq_of_mem_parabolic_weyl_inversionRadical`.** For inversion coordinates `x`, `x'`, if `(w_σ⁻¹ n(x)) (w_σ⁻¹ n(x'))⁻¹ ∈ P_B`, then `x = x'`. Here `n(x) = inversionRadical F B σ x`.

  Proof. The element `m = n(x) n(x')⁻¹` lies in `inversionUnipotent F τ` by `inversionRadical_mem_inversionUnipotent` (from `InversionBruhatUniqueness`), and the hypothesis says `t⁻¹ m t ∈ P_B`. The previous item gives `n(x) = n(x')`, and `inversionRadical_injective` gives `x = x'`.

## Flag Gram matrices

- `blockIdempotent B i` is the diagonal matrix `E_i` with entry `1` at the coordinates `a` with `blockIndex B a = i` and `0` elsewhere.
- `flagGram B X i = Xᴴ E_i X`. `flagGram_apply` gives its entries: `∑_a conj(X_{aj}) [blockIndex B a = i] X_{al}`.
- `IsBlockDiagonal.mul_blockIdempotent` and `isBlockDiagonal_of_commute`: a matrix is block diagonal (`IsBlockDiagonal B`, from `LeviConjugationMeasure`: `M_{pq} = 0` whenever `p` and `q` lie in different blocks) if and only if it commutes with every `E_i`.
- `flagGram_mul_left`: if `u` is block diagonal with `uᴴ u = 1`, then `flagGram B (u X) i = flagGram B X i`.
- `flagGram_mul_right`: `flagGram B (X Y) i = Yᴴ (flagGram B X i) Y`. `flagGram_mul_right_apply` writes its entries as `∑_{a,b} conj(Y_{aj}) Y_{bl} (flagGram B X i)_{ab}`.
- **`isBlockDiagonal_of_flagGram_eq`.** If `X Xᴴ = 1`, `X' X'ᴴ = 1` and `flagGram B X i = flagGram B X' i` for all `i`, then `X' Xᴴ` is block diagonal. Indeed `X' Xᴴ E_i = X' (Xᴴ E_i X) Xᴴ = X' (X'ᴴ E_i X') Xᴴ = E_i X' Xᴴ`, so `X' Xᴴ` commutes with every `E_i`.
- `mem_parabolic_of_isBlockDiagonal`: an invertible block diagonal matrix lies in `P_B`.
- `FlagIndex B = (Fin B.length × Fin N × Fin N) × Bool` and `flagCoordinate B ((i, j, l), b) X` is the real part (`b = false`) or the imaginary part (`b = true`) of `(flagGram B X i)_{jl}`. These are continuous in `X` (`continuous_flagCoordinate`), and they determine the flag Gram matrices (`flagGram_eq_of_flagCoordinate_eq`).
- `flagCoordinate_mul_right_mem`: for any family `M : T → Matrix (Fin N) (Fin N) F` and any matrix `Y`, the function `t ↦ flagCoordinate B α (M t * Y)` (as a complex-valued function) lies in the complex span of the functions `t ↦ flagCoordinate B β (M t)`, `β : FlagIndex B`. This follows from `flagGram_mul_right_apply` by taking real and imaginary parts.

## Multipliers of `I(π, s)`

**`mul_mem_inducedKFinite`.** Let `π : Blocks F B`, `s : Fin B.length → ℂ`, and let `w : GL_N(F) → ℂ` satisfy:

- `hws`: `w` is smooth (`ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ w`);
- `hwP`: `w(p g) = w(g)` for all `p ∈ P_B` and all `g`;
- `hwK`: `w` is `K`-finite (`IsTranslateFinite`, from `TranslateFinite`: its right translates by `K` span a finite-dimensional space).

Then for every `f ∈ inducedKFinite π s`, the product `w f` lies in `inducedKFinite π s`.

Proof. The product of smooth functions is smooth (`LeviTensor.contMDiff_mul_fun`). Left invariance gives `slice B s (w f) g = w(g) · slice B s f g`, so `w f` is a covariant function (`covariantFunctions π s`, from `Basic`) when `f` is. For an iterated right derivative, induct on the list of directions. The Leibniz rule `LeviTensor.rightDerivative_mul` (from `LeviDerivative`) splits a derivative of `w f` into two products. In the first, the derivative of `w` is again smooth (`contMDiff_rightDerivative`) and left invariant under `P_B` (`rightDerivative_mul_left_of_eq`, both from `PrincipalSeriesStability`). In the second, the derivative of `f` again lies in `inducedSpace π s` (`rightDerivative_mem_inducedSpace`). `K`-finiteness of the product follows from `isTranslateFinite_mul`.

## Flag polynomials of a compact Iwasawa factor

Fix a smooth compact Iwasawa factor `κ : LeviTensor.CompactFactor F N` (from `LeviIwasawa`). This is a map `κ` on matrices that is smooth on the invertible matrices, with `κ(x)` unitary and `x κ(x)*` upper triangular for every `x ∈ GL_N(F)`. `κ.part x` is `κ(x)` as an element of `K`, and `κ.parabolicPart B x = x κ(x)⁻¹ ∈ P_B`.

- `flagGram_toFun_of_part_eq`: if `κ.part x = m k` with `m` in the image of the block Levi (`B.leviEmbedding F`) and `k ∈ K`, then `κ(x)` and `k` have the same flag Gram matrices. Here `m = κ.part x · k⁻¹` is unitary and block diagonal (`isBlockDiagonal_leviEmbedding`), so `flagGram_mul_left` applies.
- `flagGram_toFun_mul_left`: for `p ∈ P_B`, `κ(p g)` and `κ(g)` have the same flag Gram matrices.
- `flagGram_toFun_mul_unitary`: for `k ∈ K`, `κ(g k)` and `κ(g) k` have the same flag Gram matrices.

  Both use `LeviTensor.CompactFactor.exists_leviCompact_of_eq_mul`: if `x = p k` with `p ∈ P_B` and `k ∈ K`, then `κ.part x = m k` with `m` in the block Levi.
- **`mul_inv_mem_parabolic_of_flagGram_eq`.** If `κ(x)` and `κ(x')` have the same flag Gram matrices, then `x' x⁻¹ ∈ P_B`. Indeed `κ.part x' (κ.part x)⁻¹ = κ(x') κ(x)*` is block diagonal by `isBlockDiagonal_of_flagGram_eq`, hence in `P_B`. Then `x' x⁻¹ = p(x') (κ.part x' (κ.part x)⁻¹) p(x)⁻¹` with `p = κ.parabolicPart B`.
- `flagPolynomial κ B P g` is the complex polynomial `P : MvPolynomial (FlagIndex B) ℂ` evaluated at the flag coordinates of `κ(g)`.
- `contDiffOn_flagCoordinate` and `contMDiff_flagPolynomial`: flag coordinates of `κ` are smooth on the invertible matrices, and flag polynomials are smooth on `GL_N(F)`.
- `flagPolynomial_mul_left`: flag polynomials are left invariant under `P_B`.
- `isTranslateFinite_flagCoordinate` and `isTranslateFinite_flagPolynomial`: they are `K`-finite. By `flagGram_toFun_mul_unitary` and `flagCoordinate_mul_right_mem`, the right translates of a flag coordinate by `K` lie in the finite-dimensional span of all flag coordinates. Polynomials follow by induction, with `isTranslateFinite_const`, `isTranslateFinite_add` and `isTranslateFinite_mul`.
- **`flagPolynomial_mul_mem_inducedKFinite`.** For every `P` and every `f ∈ inducedKFinite π s`, `flagPolynomial κ B P · f ∈ inducedKFinite π s`. This is `mul_mem_inducedKFinite` applied to the previous items.

## Source

Mœglin and Waldspurger define the operators `M(σ, π, ·)` and their normalizations in §I.1, p. 607. On pp. 608–609 they invoke holomorphy and nonvanishing of the normalized operators for tempered blocks on the closed inversion cone. The results here are derived inputs for the nonvanishing of the defining integrals (module `IntertwiningIntegralNonvanishing`). The article does not contain them. [Mœglin–Waldspurger, Le spectre résiduel de GL(n), Ann. Sci. ÉNS 22 (1989), §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)
