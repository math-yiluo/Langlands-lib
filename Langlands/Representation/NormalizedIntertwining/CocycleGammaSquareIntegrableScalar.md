# Opposite compositions for essentially square-integrable blocks

Let `F` be a `p`-adic field, `ψ` a unitary additive character and `ν` the
self-dual Haar measure for `ψ`. Assume the standard two-block gamma composition
for essentially square-integrable blocks
(`SquareIntegrableTwoBlockGammaCompositionStatement`): for two irreducible,
admissible, essentially square-integrable blocks `π₁`, `π₂` the composite of the
self-dual unnormalized intertwining operators for the swap and its inverse is,
on a nonempty open set of parameters (at its points where both operators are
regular), the identity multiplied by the inverse of
`γ(s₁ - s₂, π₁ × π̃₂, ψ) γ(s₂ - s₁, π₂ × π̃₁, ψ)` (Moeglin–Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1; Shahidi,
*Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984)).

This module transports that relation to any number of essentially
square-integrable blocks: for a permutation `σ` and its inverse `ρ`, the
composite `M(ρ, σπ, σs) ∘ M(σ, π, s)` of self-dual unnormalized intertwining
operators is the identity multiplied by the inverse of the product, over the
inversions `(k, l)` of `σ`, of `Γ_{lk}(q^{-(s_l - s_k)}) Γ_{kl}(q^{-(s_k - s_l)})`,
where `Γ_{kl}` is the block gamma factor of `(π_k, π̃_l)` and `q` is the residue
cardinality. This is the standard reduction of the composition of intertwining
operators to rank-one (here: two-block) compositions through a reduced
decomposition of `σ` into adjacent transpositions and induction in stages.

## Declarations

- `adjacentPairParameterCLM_surjective`: for adjacent blocks `i`, `j`
  (`i + 1 = j`) the linear map `s ↦ (s_i, s_j)` is surjective.
- `adjacentGammaComposition_of_squareIntegrable F ψ ν hsi π hπ i j hij`: if all
  blocks of `π` are irreducible, admissible and essentially square-integrable,
  the two-block gamma composition (`GammaCompositionFor`) holds for every
  adjacent pair `i`, `j` of blocks.
- `exists_isBlockPairGammaFactor_contragredient F ψ ν hn ht A D hA hD`: for
  irreducible admissible `A`, `D` of positive ranks there is a block gamma
  factor of `(A, D̃)`.
- `inverseScalarOn_of_squareIntegrable hsi hπ Γ hΓ σ ρ h`: let all blocks of `π`
  be irreducible, admissible and essentially square-integrable, and let `Γ k l`
  be a block gamma factor of `(π_k, π̃_l)` for `k ≠ l`. For `ρσ = 1`, the
  composite `M(ρ, σπ, σs) ∘ M(σ, π, s)` multiplied by
  `∏_{(k,l) inversion of σ} Γ_{lk}(q^{-(s_l - s_k)}) Γ_{kl}(q^{-(s_k - s_l)})`
  is the identity on a dense open set (`InverseScalarOn`).
- `inversionPairRegular T σ P`: for a family of polynomials `P k l`, the regular
  function `s ↦ ∏_{(k,l) inversion of σ} P_{lk}(q^{-(s_l - s_k)}) P_{kl}(q^{-(s_k - s_l)})`;
  `regularEval_inversionPairRegular` evaluates it.
- `isOpen_dense_prod_pair_ne_zero T g S hS P hP`: let `g` label the elements of
  an index type by coordinates, and let `S` be a finite set of pairs `(k, l)`
  with `g k ≠ g l` and `P_{kl}`, `P_{lk}` nonzero polynomials. Then the set of
  `s` where `∏_{(k,l) ∈ S} P_{lk}(q^{-(s_{g l} - s_{g k})}) P_{kl}(q^{-(s_{g k} - s_{g l})})`
  is nonzero is open and dense.
- `prod_pairGamma_mul_eq q S Γ s h`: where the product of the denominators of
  the pair values is nonzero, the product of the pair gamma values times the
  product of the denominators equals the product of the numerators.
- `smul_comp_eq_of_squareIntegrable hsi hπ Γ hΓ h P Q hP hQ s hs₁ hs₂`: under the
  hypotheses of `inverseScalarOn_of_squareIntegrable`, let `P` and `Q` be
  self-dual unnormalized presentations of `M(σ, π, ·)` and `M(ρ, σπ, ·)`. At
  every `s` where `P` is regular at `s` and `Q` at `σs`,
  `b(s) · Q(σs) ∘ P(s) = a(s) · id`, where `b` and `a` are the
  `inversionPairRegular` products of the numerators, respectively the
  denominators, of the `Γ k l`.

## Proofs

- `adjacentPairParameterCLM_surjective`: the parameter equal to `z₀` at `i`,
  `z₁` at `j` and zero elsewhere maps to `(z₀, z₁)`.
- `adjacentGammaComposition_of_squareIntegrable`: form the two-block datum
  `ρ = (π_i, π_j)` (`adjacentPairBlocks`) and take self-dual unnormalized
  presentations `P₁`, `P₂` of the swap and of its inverse
  (`unnormalizedPresentationExistence_proof`). The hypothesis `hsi` gives a
  nonempty open set `U` of two-variable parameters on which, where both
  presentations are regular, the composition scalar is the inverse of the gamma
  product. Intersect `U` with the regular loci of
  `P₁` and `P₂` and pull it back along the surjective continuous linear map
  `s ↦ (s_i, s_j)`; the pulled-back set is open and nonempty. At its points
  the two-block scalar relation becomes the adjacent-swap relation by induction
  in stages (`adjacentScalar_of_pairScalar`).
- `exists_isBlockPairGammaFactor_contragredient`: the contragredients of `A` and
  `D` are irreducible and admissible
  (`SmoothRep.isIrreducible_contragredient_iff`,
  `SmoothRep.isAdmissible_contragredient_iff`); the pairs `(A, D̃)` and `(D, Ã)`
  have block L-factors and an epsilon factor (`exists_blockPairFactors`), from
  which `exists_blockPairGammaFactor_of_factors` builds the gamma factor.
- `inverseScalarOn_of_squareIntegrable`: for every permutation `w` and adjacent
  pair `k`, `l` of positions, the blocks of `wπ` are again essentially
  square-integrable, so `adjacentGammaComposition_of_squareIntegrable` and
  `inverseScalarOn_of_gammaComposition` give the adjacent relation for the
  transposition `(k l)` with scalar
  `Γ_{w⁻¹l, w⁻¹k}(q^{(s_k - s_l)}) Γ_{w⁻¹k, w⁻¹l}(q^{-(s_k - s_l)})`. The telescope
  `inverseScalarOn_telescope` (which uses the integral cocycle relation
  `integralCocycle`, and proceeds by induction on the length of `σ`) multiplies
  these into the stated product over the inversions of `σ`.
- `isOpen_dense_prod_pair_ne_zero`: induction on `S`; each new factor is
  nonzero on a dense open set (`isOpen_dense_eval_pair_ne_zero`), and finite
  intersections of dense open sets are dense open.
- `prod_pairGamma_mul_eq`: factorwise, `(n₁/d₁)(n₂/d₂) · d₁d₂ = n₁n₂` when
  `d₁d₂ ≠ 0`, using that `RatFunc.eval` is the quotient of the evaluations of
  numerator and denominator.
- `smul_comp_eq_of_squareIntegrable`: apply `smul_comp_eq_of_inverseScalarOn`
  to the dense-open relation of `inverseScalarOn_of_squareIntegrable`. Its side
  conditions are that `a` and `b` are not identically zero (both follow from
  `isOpen_dense_prod_pair_ne_zero`, the numerators being nonzero since block
  gamma factors are nonzero, `isBlockPairGammaFactor_ne_zero`) and that the
  scalar equals `b/a` where `a ≠ 0` (`prod_pairGamma_mul_eq`).
