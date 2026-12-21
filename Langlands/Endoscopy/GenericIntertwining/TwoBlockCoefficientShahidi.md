# The signed two-block coefficient for Shahidi's block shape

`twoBlockCoefficient_shahidi` is the coefficient formula of `TwoBlockCoefficientStatement` for
Shahidi's two-block shape `B₀ = Shahidi.twoBlocks (m+1) (n+1)` with blocks
`π = twoBlockFactors π₀ π₁`. The Weyl element is the transposition `τ`. Compared with the
statement, the functional `ω` is any linear functional of the block tensor product, and the dual
pair L-polynomial `Pd` is assumed nonzero.

## Statement

Let `π₀`, `π₁` be irreducible tempered smooth representations of `GL_(m+1)(F)` and
`GL_(n+1)(F)`. Let `ψ` be a unitary additive character with self-dual Haar measure `ν`, and `ω`
a functional of the block tensor product of `B₀`. Let `Ω`, `Ω'` satisfy `JacquetFamily` for
`(B₀, π, ω)` and for `(E, τ π, ω ∘ (tensorReindex π τ)⁻¹)`, `E = permutedShape B₀ τ`, both with
the measure of `ν`. Let `L`, `e` be pair factors for the inversions of `τ`
(`IsInversionPairFactors`), and let `Pd ≠ 0` be the L-polynomial of `(π₀^∨, π₁)`
(`IsBlockPairLPolynomial`). Then there is a real `c` such that for every `s` with
`Re(s₀ - s₁) > c`, every intertwining integral `A` of `τ` at `s` with measure `ν`
(`IsIntertwiningIntegral`), and every induced vector `f`,

`TwoBlock.gamma F L e Pd (s₀ - s₁) · Ω'_(τ s)(source (A f)) = Ω_s(source f)`.

## Auxiliary results

- `exists_re_eval_reflected_spectralPoint_ne_zero`: for `q > 1` and a nonzero polynomial `P`,
  `P(q^{-(1-z)}) ≠ 0` once `Re z` is large. Indeed `|q^{-(1-z)}| = q^{Re z - 1}` eventually
  exceeds the sum of the absolute values of the roots of `P`.
- `signedCoefficient_algebra`: the scalar identity that closes the proof. If `κ l = σ₀ W`,
  `κ' l = σ₁ W` with `l ≠ 0`, `σ₀⁻¹ c Λ' = d Λ`, `g = σ₁⁻¹ (c / d)`, `X = κ Λ` and `X' = κ' Λ'`
  with `σ₀, σ₁, d ≠ 0`, then `g X' = X`.
- `isBlockPairLPolynomial_comm`: `IsBlockPairLPolynomial` is symmetric in the two blocks, by the
  Library's `isPadicSymmetricLPolynomial_comm`.

## Proof

The blocks are generic for `ψ` (`Classification.temperedUnitarityAndGenericity`) and have
central characters `ω₀`, `ω₁` (`exists_hasScalarCharacter_of_irreducible`). Fix nonzero
Whittaker functionals `ℓ₀`, `ℓ₁`. The Library's `balancedShahidiJacquetAnalytic` provides the
families `J`, `J'` of Shahidi Jacquet functionals of `ℓ₀ ⊗ ℓ₁` and `ℓ₁ ⊗ ℓ₀` for both orders of
the blocks, with the product measures of `ν`. Both are nowhere zero.

1. Shahidi's coefficient. The Library's pinned form of Shahidi 1984, Theorem 5.1
   (`Shahidi.leviPinnedLocalCoefficientReduction` applied to
   `Shahidi.leviUniformLocalCoefficientGamma` and `Shahidi.leviPinnedLocalCoefficientEvaluation`),
   gives the local coefficient `C` and a symmetric gamma factor `G` of `(π₀, π₁^∨)` with
   `C = ω₁(-1)^(m+1) G`. `leviCoefficientEquation_of_isIntertwiningIntegral` (module
   `TwoBlockShahidiRelation`) turns `C` into the relation
   `ω₀(-1)^{-(n+1)} C_num(x) Λ'(A f) = C_den(x) Λ(f)` on a right half-plane, with `C_den(x) ≠ 0`
   and `x = q^{-(s₀ - s₁)}`.
2. The gamma factor of the pair factors. `exists_blockPairGammaFactor_of_factors` builds from
   `L 0 1`, `e 0 1` and `Pd` a certified gamma factor `G'` with
   `Pd(q^{-(1-z)}) G'(q^{-z}) = L₀₁(q^{-z}) ε(z)`. By
   `isPadicSymmetricGammaFactor_of_isBlockPairGammaFactor` and uniqueness of symmetric gamma
   factors, `G = G'`. Where `Pd(q^{-(1-z)}) ≠ 0`, which holds on a right half-plane by
   `exists_re_eval_reflected_spectralPoint_ne_zero`, this gives
   `TwoBlock.gamma F L e Pd z = G(q^{-z})`.
3. Multiplicity one. `source_eq_mul_leviSourceFunctional` and
   `target_eq_mul_leviTargetFunctional` give `Ω_s(source f) = κ Λ(f)` and
   `Ω'_(τ s)(source f') = κ' Λ'(f')`.
4. The constants. For a vector `v = v₀ ⊗ v₁` with `(ℓ₀ ⊗ ℓ₁)(v) ≠ 0`,
   `source_coefficient_test` and `target_coefficient_test_reindex` give
   `κ (ℓ₀ ⊗ ℓ₁)(v) = ω₀(-1)^(n+1) ω(e⁻¹ v)` and `κ' (ℓ₀ ⊗ ℓ₁)(v) = ω₁(-1)^(m+1) ω(e⁻¹ v)`.
5. On the intersection of the half-planes, `signedCoefficient_algebra` combines these
   equations with `G(x) = ω₁(-1)^{-(m+1)} C_num(x) / C_den(x)`.

The proof first replaces the goal by `False` (proof by contradiction), so that the many case
analyses on existential statements run against a small goal. This only affects elaboration
cost.
