# Discrete series blocks of `GL_2(ℝ)` as distributional quotients of a principal series

Write `K = O(2)` (`unitaryCompact ℝ 2`), `r(θ) = blockRotation 2 0 θ`, `ε = diag(-1, 1)` (`epsUnit`), `R(X)` for the right derivative `rightDerivative` and `R(y)` for right translation. A *distribution transform* `T = distributionTransform ℝ D c ν` is given by finitely many words `D_j` of matrices, coefficients `c_j` and measures `ν_j` on `K`, and acts by `T f(g) = ∑ⱼ c_j ∫_K R(D_j)(f(g ·))(k) dν_j(k)`, where `R(D_j)` is the iterated right derivative along the word `D_j`. Left Fourier multipliers, their symbols, the lifted symbol `liftMult m μ` and the principal series vectors `P_j = hiP t m j` are as in the module `GLTwoDiscreteTransform`. `E = lowestVector t k` is the lowest weight vector of the module `GLTwoLowestVector`.

The module shows: let `b` be an irreducible admissible block of `GL_2(ℝ)` whose Langlands parameter (`IsRealLanglandsParameter`) is the single real induction block of a complex character datum `d` (of positive weight, by the definition of a parameter). Then a distribution transform with finite measures and skew-symmetric letters maps the `K`-finite functions of the principal series of the characters `(cLow d, cHigh d)` (`psChar d`) into, and onto, the `K`-finite functions of `b`. This is the form in which a discrete series of `GL_2(ℝ)` enters the distributional-quotient property `PrincipalSeriesDistributionQuotientFor` of the module `PrincipalSeriesDistributionQuotient`. The construction is a direct argument with the explicit vectors of the modules `GLTwoLowestVector`, `GLTwoWeightVectors`, `GLTwoPrincipalKFinite` and `GLTwoDiscreteTransform`; it is not taken from a published proof.

## Statements

Distribution transforms as Fourier multipliers (with the Borel structure on `K`):

- `isFourierMultiplier_distributionTransform`: if all `ν_j` are finite and, for every smooth `f` and every `g`, the series `∑ₙ λ(n) f̂ₙ(g) / 2π` converges to `T f(g)`, then `T` is a left Fourier multiplier with symbol `λ`.
- `exists_fourierMultiplier`: if `‖λ(n)‖ ≤ C (1 + |n|)^p` for all `n`, there is a distribution transform with finite measures and letters `X` satisfying `Xᵀ = -X` that is a left Fourier multiplier with symbol `λ`.
- `norm_liftMult_le`: if `‖μ(n)‖ ≤ C (1 + |n|)^q`, then `‖liftMult m μ n‖ ≤ C (1 + m)^m (1 + |n|)^{m+q}`.

`K`-finiteness:

- `epsUnit_mem`: `ε ∈ K`.
- `weightVector_mem_kFiniteVectors`: every weight vector `w_{a,q,u,v}` of `GLTwoWeightVectors` is `K`-finite for right translation: its right `K`-translates lie in the span of `w_{a,q,u,v}` and `w_{a,q,v,u}`.
- `rightDerivative_mem_KFinite`, `rightTranslation_mem_KFinite`: the `K`-finite functions of a block are stable under `R(X)` for every real `X`, and under `R(k)` for `k ∈ K`.

Realization:

- `realization_of_lowestVector`: let `b` be an irreducible admissible block of `GL_2(ℝ)`, `t ∈ ℂ`, `m ≥ 1`, `k = m + 1`. Let `φ ≠ 0` be a `K`-finite function of `b` with `IsHoloEigen (2t + k) φ` (that is `2 R(E₁₁) φ + 2i R(E₁₂) φ = (2t + k) φ`), `R(1) φ = 2t φ` and `φ(g r(θ)) = e^{ikθ} φ(g)`. Let `χ` be characters such that every `P_j` is a `K`-finite function of the principal series of `χ` and these `P_j` span its `K`-finite functions. Then there is a distribution transform `T` with finite measures and skew-symmetric letters with `T f ∈ b` for every `K`-finite `f` of the principal series, and every `K`-finite function of `b` is `T f'` for such an `f'`.
- `psChar_isCharacter`: each `psChar d i` is continuous, takes the value `1` at `1` and is multiplicative. Positions `0` and `1` carry `cLow d` and `cHigh d`, later positions the trivial character.
- `real_discreteBlock_distributionQuotient`: let `b` be an irreducible admissible block of `GL_2(ℝ)` with `IsRealLanglandsParameter b [RealBlock.induced d]`. Then there is a distribution transform with finite measures and skew-symmetric letters that maps the `K`-finite functions of `principalSeries ℝ 2 (psChar d)` into the `K`-finite functions of `b`, and onto them.

## Proofs

`isFourierMultiplier_distributionTransform` takes smoothness and the commutation `R(X) T f = T R(X) f` from `distributionTransform_smooth` (module `DistributionTransformSmooth`). `exists_fourierMultiplier` combines it with `exists_circleDistribution` (module `CircleDistribution`), which builds the distribution from a polynomially bounded symbol. `norm_liftMult_le` bounds the binomial coefficient `C(a, m)` with `a = ⌊(|n| + m - 1)/2⌋ ≤ |n| + m` by `a^m ≤ (1 + m)^m (1 + |n|)^m`.

`weightVector_mem_kFiniteVectors` writes `k ∈ K` as `r(θ)` or `r(θ) ε` (`unitaryCompact_two_cases`). By `weightVector_mul_rot` and `weightVector_mul_epsUnit`, the translate of `w_{a,q,u,v}` is `e^{i(v-u)θ} w_{a,q,u,v}` or `(-1)^q e^{i(u-v)θ} w_{a,q,v,u}`. The stability lemmas are the derivative and translation fields of a block together with the general facts `rightDerivative_mem_kFiniteVectors` and `rightTranslation_mem_kFiniteFunctions`.

`realization_of_lowestVector`. Smoothness and moderate growth of `φ` come from the block. `exists_lowestTransform` (module `GLTwoLowestTransform`) gives a polynomially bounded symbol `μ` such that `φ(g) = ∑ₙ μ(n) Êₙ(g) / 2π` for every `g`. `exists_fourierMultiplier` turns `μ` into a distribution transform `T'`, and the lifted symbol `liftMult m μ`, bounded by `norm_liftMult_le`, into a distribution transform `T`. Uniqueness of sums gives `T' E = φ`. Then `hiP_eq_lowestVector` gives `T P_m = φ`.

The remaining `T P_j` lie in `b`:

- For `0 ≤ j ≤ m - 1`, `P_j = w_{·,·,m-1-j,j}` has left Fourier coefficients only in degrees `|n| ≤ m - 1`, where the lifted symbol vanishes (`liftMult_eq_zero`), so `T P_j = 0` (`IsFourierMultiplier.weightVector_eq_zero`).
- For `j ≥ m`, induction on `j` with the recursion `rightDerivative_e12_hiP`. It reads `(m - 1 - j) P_{j+1} = 2i R(E₁₂) P_j - (2j - m + 1) P_j + j P_{j-1}`, the coefficient `m - 1 - j` is nonzero, and `T` commutes with `R(E₁₂)`. So `T P_{j+1}` is a combination of `R(E₁₂) T P_j`, `T P_j` and `T P_{j-1}`, which lie in `b` by induction and the stability lemmas. The induction starts from `T P_m = φ` and `T P_{m-1} = 0`.
- For `j ≤ -1`, `R(ε) P_{m-1-j} = (-1)^{m+1} P_j` (`weightVector_mul_epsUnit`), and `T` commutes with right translations (`distributionTransform_rightTranslation`). So `T P_j = (-1)^{m+1} R(ε) T P_{m-1-j}`, with `m - 1 - j ≥ m`.

By the spanning hypothesis and linearity of `T` on smooth functions (`Submodule.span_induction`), `T` maps every `K`-finite function of the principal series into `b`. So `T` defines a linear map `L` from these functions to the `K`-finite functions of `b`. Its range is stable under `K`: `T` commutes with right translations, and `principalSeriesRep` is right translation. It is stable under `ℂ ⊗ 𝔤𝔩₂(ℝ)`: on `z ⊗ Y`, `T` commutes with `R(Y)`, and the principal series acts by `R(Y)` (`principalSeriesLie_one_tmul_apply_coe`); the general element is a sum of such tensors (`TensorProduct.inductionOn`). Irreducibility of `b` (`IsIrreducibleGKModule`) makes the range `0` or everything. It contains `φ = T P_m ≠ 0`, so it is everything, which is surjectivity.

`psChar_isCharacter` unfolds `realPositionCharacter` at positions `0`, `1` and beyond. At the first two it is the value in `ℂ` of a continuous homomorphism `ℝ^× → ℂ^×` (`RealCharacterData.character`).

`real_discreteBlock_distributionQuotient`. The parameter gives `d.weight > 0`, so `m = |weight d| ≥ 1`, and a nonzero intertwiner `A` from the `K`-finite functions of `realStandardModule 2 [RealBlock.induced d]` to those of `b`. The source is irreducible (`realTemperedStandardIrreducible`), and the kernel of `A` is a `(𝔤, K)`-submodule, so `A` is injective. Take `E = lowestVector (exponent d) (m + 1)`. It lies in the standard module (`lowestVector_mem_realStandardModule`), it is `K`-finite (`lowestVector_eq_weightVector` and `weightVector_mem_kFiniteVectors`), and `E(1) = 1`, so `E ≠ 0`. Put `φ = A E ≠ 0`. Since `A` carries `R(X) E` to `R(X) φ` and `R(k) E` to `R(k) φ`, the identities `2 R(E₁₁) E + 2i R(E₁₂) E = (2t + k) E` (`isHoloEigen_lowestVector`), `R(1) E = 2t E` (`rightDerivative_one_lowestVector`) and `E(g r(θ)) = e^{ikθ} E(g)` (`lowestVector_mul_rot`) pass to `φ`, with `t = exponent d`. The principal series vectors `psVector d j` are the vectors `P_j` for `t = exponent d` (`psVector_eq_hiP`). They are `K`-finite functions of the principal series of `psChar d` (`psVector_mem_kFiniteFunctions`) and span its `K`-finite functions (`mem_span_psVector`). So `realization_of_lowestVector` applies.
