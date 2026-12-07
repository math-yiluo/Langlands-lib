# Reduction of archimedean adjacent holomorphy on the unitary axis to the adjoint relation

## Statement

`AdjacentUnitaryHolomorphyReductionStatement` is the implication

`AdjointStatement → NormalizedCocycleStatement → UnnormalizedPresentationExistence →
AdjacentUnitaryHolomorphyStatement`

between four statements about the intertwining operators of `GL_N(ℝ)` and `GL_N(ℂ)`, each a
conjunction of the case `F = ℝ` and the case `F = ℂ`:

- `AdjointStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint`): Mœglin–Waldspurger's
  property (4) of §I.1. For irreducible admissible blocks with positive definite Hermitian
  forms `h_i` that are `K`-invariant and skew under `𝔤𝔩_{N_i}(F)`, and for sesquilinear forms
  `H₀`, `H` on functions on the block Levis that are the products of the `h_i` on pure tensors
  of `K`-finite vectors, `∫_K H(g(k), (N(σ, π, s) f)(k)) dk` equals
  `∫_K H₀((N(σ⁻¹, σπ, -σs̄) g)(k), f(k)) dk` whenever both operators are holomorphic at the
  respective points and the four slices lie in the algebraic tensor products.
- `NormalizedCocycleStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle`): the cocycle relation
  (1) of §I.1, `N(σ'σ, π, s) = N(σ', σπ, σs) N(σ, π, s)`, in the form of an identity between
  numerators and denominators of normalized presentations, for irreducible admissible blocks.
- `UnnormalizedPresentationExistence` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence`): for
  every Haar measure on `F`, irreducible admissible blocks `π` and permutation `σ`, the
  unnormalized operator `M(σ, π, ·)` has a meromorphic presentation.
- `AdjacentUnitaryHolomorphyStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphy`):
  the first assertion of MW's property (3) for the transposition `(i i+1)` of two adjacent
  blocks: for irreducible admissible unitarizable blocks and `Re(s_i - s_{i+1}) = 0`,
  `N((i i+1), π, ·)` is holomorphic at `s`.

The adjoint relation, the cocycle relation and the conclusion are taken for the same additive
characters `ψ_a` and the same parameter systems `realParameterSystem` and
`complexParameterSystem`. `UnnormalizedPresentationExistence` involves no character and no
parameter system; it is used with the self-dual Haar measure `S.selfDualMeasure a` of `ψ_a`,
the measure of the normalized presentations.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed pp. 607–608. MW state (1), (3) and (4) on p. 607 and refer for the
  first assertion of (3) to Shahidi (1983, Theorem 3.1; 1984, Theorem 5.1) and to Arthur,
  J. Funct. Anal. 84 (1989), Theorem 2.1.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84. Theorem 2.1, printed pp. 28–29, lists the properties of the normalized
  operators `R_{P'|P}(π_λ)`, among them the product rule (R2),
  `R_{P''|P}(π_λ) = R_{P''|P'}(π_λ) R_{P'|P}(π_λ)`, and the adjoint rule (R4): if `π` is
  unitary, `R_{P'|P}(π_λ)* = R_{P|P'}(π_{-λ̄})`. On printed p. 50 Arthur observes that for
  unitary `π` the weighted characters `J_M(π_λ, f)`, which are built from these operators,
  are regular for imaginary `λ`, by (R4).

The implication isolates this argument for the transposition `τ = (i i+1)` and MW's
normalization. Let `π` be unitarizable and `Re(s_i - s_{i+1}) = 0`.

1. The operator `N(τ, π, s)` exchanges only the blocks `i` and `i+1`. In the compact picture
   (restriction of induced functions to `K = O(N)` or `U(N)`) it does not change when `s` is
   replaced by `s + u` with `u_i = u_{i+1}`: the twist by `u` is a character of the Levi
   subgroup `L` in which the two blocks are merged, the operator is induced from `L`
   (Arthur's induction in stages (R3)), and MW's normalizing factor depends on `s_i - s_{i+1}`
   only. So one may assume that every `s_k` is imaginary.
2. For imaginary `s` one has `-τs̄ = τs`. The adjoint relation (4) with `σ = τ` and the
   cocycle relation (1) for `τ⁻¹ τ = 1` show that, at the points of the imaginary axis where
   the operators are holomorphic, `N(τ, π, s)` preserves the `s`-independent positive form
   `f ↦ ∫_K H₀(f(k), f(k)) dk` of the compact picture, which is built from invariant forms
   of the `π_k` given by unitarizability.
3. The operator commutes with `K`, so on each `K`-isotypic part, a finite-dimensional space
   by admissibility, its matrix coefficients in orthonormal bases are bounded by `1` on a
   punctured neighbourhood of `s_i - s_{i+1}` in the imaginary axis. A function of one
   variable that is meromorphic and bounded on a segment of a line through a point has no
   pole there; so the operator is holomorphic at `s`.

Presentations of the unnormalized operators are needed to have normalized presentations at
all; in the Library's formalization a normalized presentation includes Langlands parameters
of the blocks.

## Differences from the sources

- Arthur normalizes by his factors `r_{P'|P}(π_λ)`; the Library's operators are normalized by
  MW's Rankin–Selberg factor `r(σ, π, s)`. The argument above uses only the relations (1)
  and (4) for MW's normalization, which are the hypotheses.
- MW work over any local field; here `F` is `ℝ` or `ℂ`.

## Remarks

- The cases are taken for the same field: the case `F = ℝ` of the conclusion needs only the
  cases `F = ℝ` of the three hypotheses, and likewise for `ℂ`.
- The same implication for `p`-adic fields is
  `Langlands.NormalizedIntertwining.AdjacentUnitaryHolomorphyReductionStatement` (module
  `Langlands.Representation.NormalizedIntertwining.AdjacentUnitaryHolomorphyReduction`). It
  takes an adjacent inverse identity, `NormalizedAdjacentInverseStatement`, in place of the
  cocycle relation, and does not take the existence of presentations as a hypothesis; its
  proof uses the theorem `Langlands.NormalizedIntertwining.unnormalizedPresentationExistence_proof`.
- This module states the implication and does not prove it.
