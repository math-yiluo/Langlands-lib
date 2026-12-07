# Coarse opposite compositions from a refined scalar relation

Let `B` be a block shape with refinement `S`. Each coarse block `π_i` is
identified, by an isomorphism `e_i`, with the normalized induction of the refined
blocks `δ_{i,j}` twisted by real exponents `v_{i,j}`. Let `σ` and `ρ` be
permutations of the coarse blocks with `ρσ = 1`, let `τ = refinedPermutation B S σ`,
and let `ρ_f = refinedOppositePermutation B S σ ρ`, so that `ρ_f τ = 1`
(`refinedOppositePermutation_mul`). Write `δ_D` for the flattened family of
refined blocks (`Parabolic.flattenedSmoothFamily`) and `x(s)` for the refined
parameter `refinedParameter B S v s` of a coarse parameter `s`. Its coordinate at the
refined block `(i, j)` is `s_i + v_{i,j}`.

The module upgrades a scalar relation between refined intertwining operators to
the corresponding relation between coarse operators, on a dense open set of coarse
parameters. It is the step that turns a two-block gamma relation for the refined
(square-integrable) data into one for the coarse blocks.

## Declarations

- `isOpen_dense_regularEval_refinedParameter`: let `b` be a regular function in
  variables indexed by `κ`, and let `g` assign a refined block to each variable.
  The set of coarse `s` with `b(k ↦ x(s)_{g k}) ≠ 0` is open, and it is dense once
  it is nonempty. The function `s ↦ b(k ↦ x(s)_{g k})` is the evaluation of the
  affine pullback `regularFunctionAffinePullback` of `b` along
  `s ↦ (k ↦ s_{i_k} + v_{i_k, j_k})`, where `(i_k, j_k)` is the refined block that
  `flattenBlockEquiv` assigns to `g k`. The pullback is entire, so
  `IsEntire.isOpen_ne_zero` and `IsEntire.dense_ne_zero` apply.
- `div_smul_eq_of_smul_eq`: in a complex vector space, `b • X = a • Y` and `a ≠ 0`
  give `(b / a) • X = Y`.
- `exists_dense_smul_comp_eq_of_refined`, the main theorem. Assume:
  - the existence of presentations of unnormalized intertwining operators for the
    self-dual measure (`UnnormalizedPresentationExistence`);
  - that the coarse blocks are admissible and the refined blocks are irreducible
    and admissible;
  - regular functions `a` and `b` in the refined variables such that for all
    self-dual presentations `P` of `M(τ, δ_D, ·)` and `Q` of
    `M(ρ_f, τδ_D, ·)`, and every refined parameter `x` with `P` regular at `x` and
    `Q` regular at `τx`,
    `b(x) · Q(τx) ∘ P(x) = a(x) · id`;
  - that `a(x(s)) ≠ 0` for some coarse `s`.

  Then there is a dense open set `U` of coarse parameters such that for every
  `s ∈ U`, `a(x(s)) ≠ 0`. Moreover, for all self-dual presentations `M₁` of
  `M(σ, π, ·)` and `M₂` of `M(ρ, σπ, ·)` with `M₁` regular at `s` and `M₂` regular
  at `σs`,
  `(b(x(s)) / a(x(s))) · M₂(σs) ∘ M₁(s)` is the identity of the induced
  representation at `s` (`inducedIdentity`).

## Proof of the main theorem

1. The existence hypothesis gives self-dual presentations `P₁` of `M(τ, δ_D, ·)`
   and `Q` of `M(ρ_f, τδ_D, ·)`.
2. A coarse parameter at which `Q` is regular after refinement. Transporting `Q`
   along the equality of shapes `permutedShape_flatten`
   (`exists_unnormalizedPresentation_shapeCast`) gives a presentation `P₂` of the
   refined operator of `ρ` for the data permuted by `σ`. The regularity of `P₂`
   at a refined parameter matches the regularity of `Q` at the corresponding
   parameter (`refinedFlatten_parameter_eq`).
   `exists_regular_refinedParameter_of_unnormalized` gives a coarse parameter `s'`
   of the permuted shape at which `P₂` is regular. For `s₀ = s' ∘ σ` the permuted
   parameter `σs₀` is `s'`, so `Q` is regular at `τx(s₀)`.
3. The dense open set. `U` is the intersection of three sets of coarse `s`: the
   denominator of `P₁` does not vanish at `x(s)`; the denominator of `Q` does not
   vanish at `τx(s)`, that is, at `k ↦ x(s)_{τ⁻¹ k}`; and `a(x(s)) ≠ 0`. Each set
   is nonempty: by `exists_regular_refinedParameter_of_unnormalized` for `P₁`, by
   step 2 for `Q`, and by assumption for `a`. So each set is open and dense by
   `isOpen_dense_regularEval_refinedParameter`, and so is their intersection
   (`isOpen_dense_inter`).
4. Let `s ∈ U`. The hypothesis on `a` and `b`, applied to `P₁` and `Q` at `x(s)`,
   gives `b · Q ∘ P₁ = a · id`, so `(b / a) · Q ∘ P₁ = id` by
   `div_smul_eq_of_smul_eq`. On compact restrictions, `(b / a) · Q ∘ P₁` therefore
   reindexes the block tensor by `τ` and then by `ρ_f`
   (`smul_compactRestriction_comp_of_eq_inducedIdentity`). The comparison
   theorem `smul_comp_eq_inducedIdentity_of_refined` (module
   `CocycleGammaRefinement`) then shows that `(b / a) · M₂(σs) ∘ M₁(s)` is the
   identity at `s`.
