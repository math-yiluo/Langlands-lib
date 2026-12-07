# Reduction of the two-block gamma composition to square-integrable blocks

Let `F` be a `p`-adic field, `ψ` a unitary additive character and `ν` the
self-dual Haar measure for `ψ`. For irreducible admissible representations
`π₁` of `GL_m(F)` and `π₂` of `GL_n(F)`, the two-block gamma composition
(`TwoBlockGammaCompositionStatement`) says: the composite of the self-dual
unnormalized intertwining operators for the swap of the two blocks and for
its inverse is, on a nonempty open set of parameters `s`, the identity after
multiplication by `γ(s₂ - s₁, π₂ × π̃₁, ψ) γ(s₁ - s₂, π₁ × π̃₂, ψ)`, the gamma
factors evaluated at `q^{-(s₂ - s₁)}` and `q^{-(s₁ - s₂)}` (Moeglin–Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1; Shahidi,
*Fourier transforms of intertwining operators and Plancherel measures for
GL(n)*, Amer. J. Math. 106 (1984)).

This module proves `twoBlockGammaCompositionReduction :
TwoBlockGammaCompositionReductionStatement`: the two-block gamma composition
follows from its case of essentially square-integrable blocks
(`SquareIntegrableTwoBlockGammaCompositionStatement`). This is the standard
reduction through the Langlands classification: each `π_i` is a quotient of a
standard module induced from essentially square-integrable blocks, the
composition of intertwining operators for the standard modules is computed
block by block, and the Rankin–Selberg gamma factor of a pair is the product of
the gamma factors of the pairs of square-integrable blocks.

## Declarations

- `ratFunc_eval_prod s f z h`: if no denominator of the rational functions
  `f i`, `i ∈ s`, vanishes at `z`, then the denominator of `∏ f i` does not
  vanish at `z` and the value of the product at `z` is the product of the
  values.
- `prod_prod_eval_mul_eq_div Γ₁ Γ₂ z₁ z₂ hne`: for finite families of rational
  functions `Γ₁ a b` and `Γ₂ b a` such that the product of the denominator
  values of all `Γ₂ b a` at `z₂` and all `Γ₁ a b` at `z₁` is nonzero, the product
  `(∏_b ∏_a Γ₂ b a)(z₂) · (∏_a ∏_b Γ₁ a b)(z₁)` equals the product of the
  numerator values divided by the product of the denominator values.
- `prod_refinedInversions B S σ f`: a product over the inversions of the
  refined permutation `refinedPermutation B S σ` is the product over the
  inversions `(i, j)` of `σ` and over the pairs `(a, b)` of a refined block `a`
  of `i` and a refined block `b` of `j` of the values at the corresponding pair
  of refined positions.
- `regularEval_inversionPairRegular_refined B S σ T P s`: for polynomials `P`
  indexed by pairs of refined blocks, the `inversionPairRegular` product of the
  refined permutation evaluated at the refined parameter of `s` with zero inner
  exponents is
  `∏_{(i,j) inversion of σ} ∏_{a, b} P_{jb, ia}(q^{-(s_j - s_i)}) P_{ia, jb}(q^{-(s_i - s_j)})`.
- `isBlockPairGammaFactor_unique`: a block pair gamma factor is unique.
- `exists_blockPairGammaFactors_of_pos ψ ν hn ht hD d dv e ev a b ...`: the
  statement of `exists_blockPairGammaFactors` for representations `A`, `D` of
  arbitrary positive ranks `n`, `t`, with the gamma factor of `(A, D̃)` given as
  a block pair gamma factor: it is the product, over pairs of blocks of the
  square-integrable data `d` of `A` and `e` of `D`, of block pair gamma factors
  of `(d.blocks j, (e.blocks k)~)`.
- `exists_selfDualPresentation_of_refinement ψ ν B S σ W δ v e hW hδ`: if each
  admissible block `W_i` is isomorphic to the normalized induction of
  irreducible admissible refined blocks `δ_{i,j}` twisted by real exponents
  `v_{i,j}`, then the unnormalized intertwining operator of `σ` on `W` has a
  self-dual rational presentation (`IsSelfDualUnnormalizedPresentation`).
- `permutationInversions_swap_zero_one`: the only inversion of the
  transposition of `Fin 2` is `(0, 1)`.
- `twoBlockGammaCompositionReduction`: the reduction statement.

## Proofs

- `ratFunc_eval_prod`: induction on `s`; the denominator of a product divides
  the product of the denominators (`RatFunc.denom_mul_dvd`), and evaluation is
  multiplicative where both denominators are nonzero (`RatFunc.eval_mul`).
- `prod_prod_eval_mul_eq_div`: by `ratFunc_eval_prod` (applied to the inner and
  outer products) both values are products of values; after exchanging the
  order of the products of `Γ₂`, the identity holds factorwise, since the value
  of a rational function is the quotient of the numerator and denominator
  values.
- `prod_refinedInversions`: write the product over the inversion set as a
  product over its subtype, transport along `refinedInversionEquiv` and split
  the resulting product over a sigma type and over pairs.
- `regularEval_inversionPairRegular_refined`: evaluate with
  `regularEval_inversionPairRegular`, reindex with `prod_refinedInversions`, and
  use that the refined parameter at the position of the refined block `a` of
  `i` is `s_i`.
- `isBlockPairGammaFactor_unique`: for positive ranks a block pair gamma factor
  is a Langlands gamma factor, which is unique
  (`IsLanglandsPairGammaFactor.unique`); for a rank zero there is none.
- `exists_blockPairGammaFactors_of_pos`: write the ranks as `r + 1`, `u + 1` and
  apply `exists_blockPairGammaFactors`.
- `exists_selfDualPresentation_of_refinement`: the flattened refined blocks are
  irreducible and admissible, so the refined operator of
  `refinedPermutation B S σ` has a self-dual presentation
  (`unnormalizedPresentationExistence_proof`). It is regular at some refined
  coarse parameter (`exists_regular_refinedParameter_of_unnormalized`), and its
  pullback `refinementPullback` presents the coarse operator for the same Haar
  measure (`isUnnormalizedPresentation_refinementPullback`).
- `permutationInversions_swap_zero_one`: by `decide`.
- `twoBlockGammaCompositionReduction`. Let `π = (π₀, π₁)` be irreducible and
  admissible, `σ` the swap, `M₁`, `M₂` self-dual presentations of the two
  operators and `G₁`, `G₂` the block pair gamma factors of `(π₀, π̃₁)` and
  `(π₁, π̃₀)`.
  1. Choose square-integrable data `d_i` of `π_i` and `dv_i` of `π̃_i` with
     matched blocks (`exists_squareIntegrableData_contragredient`). The
     standard modules `W_i` of the `d_i` (`standardBlocks`) are admissible
     (`Parabolic.normalizedInductionAdmissibility`), map onto the `π_i`
     (`exists_surjective_standardBlocks`), and are the normalized inductions of
     the blocks of `d_i` with zero exponents (`standardBlocksRefinementIso`).
     By `exists_selfDualPresentation_of_refinement`, the operators of `σ` on `W`
     and on `σW` have self-dual presentations `N₁`, `N₂`.
  2. For each pair `(q, q')` of refined blocks choose a block pair gamma factor
     `Γ'_{q q'}` of `(δ_q, δ̃_{q'})`
     (`exists_isBlockPairGammaFactor_contragredient`). With `a` and `b` the
     `inversionPairRegular` products of the denominators and the numerators of
     these factors over the inversions of the refined permutation,
     `smul_comp_eq_of_squareIntegrable` (which uses the hypothesis for
     essentially square-integrable blocks) gives the refined relation
     `b · M(ρ_f) ∘ M(τ) = a · id` at all regular refined parameters. The
     function `a` does not vanish identically on refined coarse parameters
     (`isOpen_dense_prod_pair_ne_zero`, using that a refined inversion lies
     over a coarse inversion, `mem_refinedPermutationInversions_iff`).
     `exists_dense_smul_comp_eq_of_refined` then gives a dense open set `U₀` on
     which `a ≠ 0` and `(b/a) · N₂ ∘ N₁ = id`.
  3. On the dense open set `U₀ ∩ {N₁ regular at s} ∩ {N₂ regular at σs}`, the
     scalar relation descends through the surjections `W_i → π_i`
     (`unnormalizedScalar_of_quotient`) to `(b/a) · M₂ ∘ M₁ = id`.
  4. By `exists_blockPairGammaFactors_of_pos` and uniqueness,
     `G₁ = ∏_{a,b} Γ'_{(0,a),(1,b)}` and `G₂ = ∏_{b,a} Γ'_{(1,b),(0,a)}`. Since
     `(0, 1)` is the only inversion of `σ`,
     `regularEval_inversionPairRegular_refined` writes `a` and `b` as double
     products over the blocks of `d₀` and `d₁`, and `prod_prod_eval_mul_eq_div`
     identifies `b/a` with `G₂(q^{-(s₁ - s₀)}) G₁(q^{-(s₀ - s₁)})`.
