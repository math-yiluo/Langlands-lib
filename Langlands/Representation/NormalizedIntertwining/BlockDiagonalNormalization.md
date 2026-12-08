# Normalized presentations in stages for block-diagonal permutations

Let `w = blockDiagonalPermutation B S σ` permute the inner blocks of every outer block `g` by
`σ g`. Mœglin–Waldspurger (§I.1, printed p. 607) normalize `M(σ, π, s)` by
`r(σ, π, s) = ∏_{(i,j) ∈ inv(σ)} L(s_i − s_j, π_i × π̃_j) / (L(1 + s_i − s_j, π_i × π̃_j) ε(s_i − s_j, π_i × π̃_j, ψ))`.
Since `inv(w)` is the disjoint union of the `inv(σ g)` (module `BlockDiagonalGeometry`), the
factor `r(w, ·)` is the product of the inner factors. This module proves that the family in
stages built from normalized presentations of the inner operators (module
`BlockDiagonalFamily`) is a normalized presentation of `N(w, ·)`.

## Pair factors

- `flatPairData B S d L` spreads pair data `L g a b` of the inner blocks to pairs of flattened
  blocks, with default `d` for pairs in different outer blocks; `flatPairData_apply` evaluates it
  at `(e⟨g, a⟩, e⟨g, b⟩)`.
- `normalizingNumerator_blockDiagonal` and `normalizingDenominator_blockDiagonal`: the
  normalizing numerator and denominator of `w`, for the spread pair data, at `u'` are the
  products over `g` of those of `σ g` at the inner parameters `unflatParameter u' g`
  (`prod_blockDiagonal_inversions`).
- `isInversionPairFactors_blockDiagonal`: if `L g`, `ε g` are the Rankin–Selberg
  L-polynomials and ε-monomials of the pairs in `inv(σ g)` for the blocks `δ g`
  (`IsInversionPairFactors`), the spread data are those of `inv(w)` for the flattened blocks:
  an inversion of `w` is `(e⟨g, a⟩, e⟨g, b⟩)` with `(a, b)` an inversion of `σ g`, and the
  flattened blocks there are `δ g a` and `δ g b`.

## Parameter casts and the scalars of induced maps

- `exists_isIntertwiningIntegral_of_eq` and `parameterCast_conj_eq` transport intertwining
  integrals along equalities of parameters: conjugating by the casts `inducedCast` turns the
  integral at `s` into the integral at `s'` (uniqueness, `IsIntertwiningIntegral.unique`).
- `inducedBlockMap_smul`: inducing the maps `c i • a i` multiplies the induced map by
  `∏ i, c i` (multilinearity of `PiTensorProduct.mapMultilinear`).

## The cleared relation on the convergence chamber

`stagesNumerator_smul_eq_of_integral`: let `μ` be a σ-finite measure on the field, for which
the field is a Borel space, and let the blocks be admissible. Suppose at the inner parameters
`v = unflatParameter t` every inner numerator satisfies `c g • (Q g).num (v g) = d g • A g`
with `A g` the inner intertwining integral, and `Af` is the intertwining integral of `w` at `t`.
Then `(∏ c g) • stagesNumerator t = (∏ d g) • Af`. The integral at `t` gives one at
`flatParameter v` (a cast), `blockDiagonal_integral_inStages` (module `BlockDiagonalTransport`)
identifies it with induction in stages of the `A g`, and `inducedBlockMap_smul` moves the
scalars out.

## The normalized presentation

`isNormalizedPresentation_stagesFamily`: for irreducible admissible blocks and normalized
presentations `Q g` of the `N(σ g, δ g, ·)`, `stagesFamily Q` is a normalized presentation of
`N(w, flattened δ, ·)` (`IsNormalizedPresentation`, for the self-dual measure `ν`). The proof:

1. From each `Q g` take its pair factors `L g`, `ε g`, its unnormalized presentation `Q₀ g`
   with constant `c g`, and its cleared relation. Take the spread pair factors for `w`
   (`isInversionPairFactors_blockDiagonal`) and an unnormalized presentation `P₀` of
   `M(w, ·)` (`unnormalizedPresentationExistence_proof`, the flattened blocks being
   irreducible and admissible).
2. Let `R` be `r(w, ·)⁻¹ P₀` (`normalizedScale`). It suffices to show that the cleared values
   of `stagesFamily Q` and `R` agree near one point (`RationalFamily.cross_eq_of_eventually_cross_eq`,
   module `PresentationUniqueness`), and then to unfold `R`.
3. Take `C` at least the constant of `P₀` and every `c g`, and a point `t₀` of the open chamber
   `Re(t_k − t_{k'}) > C` on `inv(w)` (`exists_inversionChamber`, `isOpen_inversionChamber`).
   On the chamber, `P₀` is regular with value the intertwining integral of `w`; at the inner
   parameters every `Q₀ g` is regular with value the inner integral, since the inner chamber
   conditions are among those of `w`. The inner cleared relations give
   `nn_g • (Q g).num = ((Q g).den · nd_g) • (Q₀ g).value`, where `nn_g`, `nd_g` are the inner
   normalizing numerator and denominator. `stagesNumerator_smul_eq_of_integral` then gives
   `(∏ nn_g) • stagesNumerator t = (∏ (Q g).den · nd_g) • P₀.value t`, which is the required
   cleared relation after the product formulas for the normalizing factors.
