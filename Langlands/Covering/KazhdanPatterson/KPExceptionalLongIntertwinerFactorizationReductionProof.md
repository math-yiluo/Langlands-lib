# Proof of the reduction of the exceptional factorization to the second realization

The module
`Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationReductionProof`
proves `KPExceptionalLongIntertwinerFactorizationReductionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerFactorizationReduction`): the
statements `KPExceptionalStarFactorizationStatement` and `KPStarInverseTransferStatement` imply
`KPExceptionalLongIntertwinerFactorizationStatement`. It proves neither of the two premises.

## Declarations

In the namespace `Langlands.KazhdanPatterson`:

- `kpSectionAverage_zero_fun`: the average `kpSectionAverage p H S hB χ ν` of the zero function
  vanishes at every point. Its integrand is `(χ(h) δ_B^{1/2}(h))⁻¹ · 0`.
- `kpExceptionalLongIntertwinerFactorizationProperties_of_star`: for restricted-product cocycle
  data `D` with coefficients killed by `n`, a lift `σ` of the rational points, a character `ε` of
  the coefficients and a measure `μ` on `𝔸_K`,
  `KPExceptionalStarFactorizationProperties D c hOpen hπ hA σ hσ ε μ` and
  `KPStarInverseTransferProperties D c hOpen hπ hA σ hσ ε` imply
  `KPExceptionalLongIntertwinerFactorizationProperties D c hOpen hπ hA σ hσ ε μ`.
- `kpExceptionalLongIntertwinerFactorizationStatement_of_star`, the proof of
  `KPExceptionalLongIntertwinerFactorizationReductionStatement`. It applies the previous theorem
  to the Kazhdan–Patterson cover with the same binders. The binders of the three statements agree,
  except that `KPStarInverseTransferStatement` has no measure on `𝔸_K` and no covolume hypothesis.

## The proof

Fix an exceptional `ω` with exponent `l`, root characters `χ` and completed L-functions `Λ`. The
second-realization factorization supplies the following data:

- `f ∈ 𝓕₀(ω)` with a flat family `F`;
- the conjugate character `ω₁`;
- a maximal abelian family `H` with `hc`, `hT` and a character `ω'` with `IsKPStarCharacter` for
  `ω₁`;
- an invariant probability measure `μ'` on `kpStarQuotient D c σ H`;
- `Ω` and `E` with clauses 1–5;
- a point `x₀` with `E x₀ 0 ≠ 0`.

The inversion formulas are applied to `ω₁`, `H`, `hc`, `hT`, `ω'` and `μ'`. Write `Φ` for
`kpSectionAverage … ω' μ'`, `σ(q)` for `σ (diagonalMatrixUnits K (Quotient.out q))` and
`T = kpStarTransfer D σ H`.

1. **The transfer of `W = E(·, 0)`.** By clause 2 of the factorization at `ν = 0 ∈ Ω`, `W`
   satisfies `W (h x) = ω'(h) δ_B^{1/2}(h) W x` on `H̃_{*,𝔸}`. The support of `q ↦ W (σ(q) x)` lies
   in the finite set of clause 3, by taking `ν = 0`. The second inversion formula therefore gives
   `Φ (T W) x = W x` for every `x`.
2. **A point `g` with `T W g ≠ 0`.** If `T W` vanished identically, then
   `W x₀ = Φ (T W) x₀ = Φ 0 x₀ = 0` by `kpSectionAverage_zero_fun`, contradicting `E x₀ 0 ≠ 0`.
   Take `t` with `IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t`
   (`exists_isBorelIwasawaDiagonal`).
3. **The function `E_g`.** Let `S` be the finite set (`Set.Finite.toFinset`) of classes `q` with
   `E (σ(q) g) ν ≠ 0` for some `ν ∈ Ω`, from clause 3 at `g`. Outside `S`,
   `E (σ(q) g) ν = 0` for every `ν ∈ Ω`. The function for the target statement is
   `E_g(ν) = ∑_{q ∈ S} E (σ(q) g) ν`. It is complex differentiable on `Ω` as a finite sum of such
   functions (`DifferentiableOn.fun_sum`, by clause 1). Since the summands of `T W g` vanish
   outside `S`, `T W g = E_g(0)` (`tsum_eq_sum`), so `E_g(0) ≠ 0`. The set `Ω` and its properties
   are those of the factorization.
4. **The identity.** Let `ν ∈ Ω` be in the range of absolute convergence, with every `Λ i j`
   analytic at `z_{ij}(ν)` and `1 + z_{ij}(ν)`. Write `P₁ = ∏ Λ(1 + z)`, `P₀ = ∏ Λ(z)` and
   `M = kpNormalizedIntertwining … w₀ (F ν) ν`.
   - By clause 5, `M ∈ 𝓕₀(ω₁)`. The first inversion formula gives
     `HasSum (q ↦ Φ M (σ(q) g)) (M g)`, and multiplying by `P₁` gives
     `HasSum (q ↦ P₁ · Φ M (σ(q) g)) (P₁ · M g)`.
   - By the identity of clause 5 at the points `σ(q) g`, the terms are `P₀ · E (σ(q) g) ν`.
   - These terms vanish outside `S`, so the family also has sum `∑_{q ∈ S} P₀ · E (σ(q) g) ν`
     (`hasSum_sum_of_ne_finset_zero`).
   - Uniqueness of sums (`HasSum.unique`) and `Finset.mul_sum` give `P₁ · M g = P₀ · E_g(ν)`.
5. **The height.** `borelIntertwiningIntegral_eq_mul_kpNormalizedIntertwining` gives
   `I_{w₀}(F ν)(g) = borelHeightCharacter (i ↦ ν (w₀⁻¹ i)) t · M g`. Here `w₀⁻¹ = w₀`
   (`Fin.revPerm_symm`), so the height character is that of `i ↦ ν (Fin.rev i)`. Then
   `P₁ · I_{w₀}(F ν)(g) = ‖t‖^{w₀ν} · (P₁ · M g) = ‖t‖^{w₀ν} · P₀ · E_g(ν)`, the identity of
   `KPExceptionalLongIntertwinerFactorizationProperties`.

The proof does not use the conjugacy of `ω₁` with `ω`, nor the analyticity hypotheses beyond
passing them to clause 5.
