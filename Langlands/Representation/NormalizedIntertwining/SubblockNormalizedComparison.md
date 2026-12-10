# Normalized operators on subrepresentations of refined products

Module `Langlands.Representation.NormalizedIntertwining.SubblockNormalizedComparison`.

Let `B` be a block shape refined by `S`, let `δ_{i,k}` be irreducible admissible blocks of
the refinement with real exponents `v_{i,k}`, and let `Y_i = i(ν^{v_{i,1}} δ_{i,1} ⊗ ⋯)`
be the twisted products. Blocks `J_i` are given with intertwining maps `ι_i : J_i → Y_i`, not necessarily injective.
Through the induced map `inducedBlockMap ι` and the refinement-in-stages equivalence
`refinementSourceEquiv`, the space `I(J, t)` maps to `I(δ, t̃)` with
`t̃ = refinedParameter B S v t`; write `E(t)` for this map. The permuted data map in the
same way, through `inducedBlockMap` of the permuted maps `ι_{σ⁻¹ i}` and
`refinementTargetEquiv`; write `Eσ(t)` for that map. When every `ι_i` is injective, `E(t)` and
`Eσ(t)` are embeddings.

## Statements

- `HasRefinedPairPolynomials F ψ ν B S J δ v`: for all blocks `i`, `j`, if `P` is the
  Rankin–Selberg polynomial of `(J_i, J_j^∨)` and `Q a b` that of `(δ_{i,a}, δ_{j,b}^∨)`
  (both in the sense of `IsBlockPairLPolynomial`), then for every `z`,
  `P(q^{-z}) = ∏_{a,b} Q a b (q^{-(z + v_{i,a} - v_{j,b})})`.
- `refinement_eval_inversionProduct_of_pairs`: under `HasRefinedPairPolynomials`, the
  product of the pair polynomials of `J` over the inversions of `σ`, at shift `c + s_i - s_j`,
  equals the product of the pair polynomials of the refined data over the inversions of the
  refined permutation `τ`, at the refined parameters.
- `refinedSubblock_cleared_eq_of_pairs`: let the blocks `δ_{i,k}` be admissible and let
  `HasRefinedPairPolynomials` hold. If `Q` presents `N(σ, J, ·)` (`IsNormalizedPresentation`)
  and `P` presents the restriction of `N(τ, δ, ·)` along `t ↦ t̃`
  (`IsRestrictedPresentation`), there are regular functions `a`, `b` of the parameter
  without zeros such that

  `a(t) P.den(t) · Eσ(t)(Q.num(t) f) = b(t) Q.den(t) · P.num(t)(E(t) f)`

  for all `t` and `f`, where `E(t)` and `Eσ(t)` are the maps above. At every point where
  both presentations are regular, dividing by `P.den(t) Q.den(t)` gives

  `P.value(t)(E(t) f) = (a(t)/b(t)) • Eσ(t)(Q.value(t) f)`.

  When the maps `ι_i` are injective, this says that `N(τ, δ, t̃)` restricted to the image of
  `I(J, t)` is `a(t)/b(t)` times `N(σ, J, t)` transported by the embeddings.

This is the compatibility of normalized operators with Langlands quotients behind the
diagram of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
Lemma I.2 and Remark I.2 (5) (pp. 609–610). MW's remark gives the multiplicativity of the
full normalizing factor for its Langlands data. Here `HasRefinedPairPolynomials` records only
the multiplicativity of the Rankin–Selberg L-polynomial factors; the epsilon monomials of the
two normalizations are not compared, and the identity allows their ratio `a/b` (a ratio of
nowhere vanishing epsilon monomials, see the proof).

## Proof

Write `U_J` and `U'` for the unnormalized presentations inside `Q` and `P₀`, the refined
presentation that `P` restricts. The pullback `refinementPullback` of `U'` along the
refinement equivalences presents `M(σ, Y, ·)` (`isUnnormalizedPresentation_refinementPullback`;
`Y_i` is admissible by `Parabolic.normalizedInductionAdmissibility`).
`unnormalized_inducedBlockMap_cross_eq` compares `U_J` with it through `ι`.

The normalizing numerators of `J` and of the refined data agree at `t` and `t̃`
(`refinement_eval_inversionProduct_of_pairs` with `c = 1`). The denominators agree after
multiplying by the epsilon monomials `c_E = inversionEpsilonRegular T σ e` and its refined
counterpart `f_E` pulled back to the coarse parameters (`c = 0` and
`normalizingDenominator_eq_poly_mul_epsilon`). Take `a = f_E` and `b = c_E`.

Compose `Q` after with `Eσ` and scale it by `(f_E, c_E)`; compose `P` before with `E`. Both
are rational families with the same source and target, since the compact charts of `E`
and `Eσ` are fixed maps (`compactRestriction_refinementSourceEquiv`,
`compactRestriction_refinementTargetEquiv`). On an open set the needed denominators are
nonzero. It lies in the convergence chamber, where the normalizing numerator is nonzero
(`exists_chamber_normalizingNumerator_ne_zero`), and its points `t` satisfy
`P₀.den(t̃) ≠ 0`, which holds on a dense set by `IsRestrictionOf`. On this set, the five
identities (the cleared relation for `Q`, the unnormalized comparison, the cleared relation
for `P₀`, the restriction relation between `P` and `P₀`, and the denominator relation)
combine linearly into the cleared identity of the two families. The coefficient is a
product of nonzero denominators, so it can be cancelled. `RationalFamily.cross_eq_of_eventually_cross_eq`
then gives the identity at every `t`. Expanding the two chart-composed families in this
identity gives the cleared identity of the statement, with `a = f_E` and `b = c_E`.
