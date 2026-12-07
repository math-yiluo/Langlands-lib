# Normalized operators on blocks refined into square-integrable factors

The module `Langlands.Representation.NormalizedIntertwining.SquareIntegrableRefinement`
treats blocks `π_i` that are isomorphic to normalized products
`δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,q_i}[v_{i,q_i}]` of real twists of irreducible unitarizable
square-integrable representations. This is the setting of the Proposition of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989), §I.11: in
`GenericSegmentDiagramStatement` each generic unitarizable block comes with such a
presentation, with exponents satisfying `|v| < 1/2` and `ε ≤ 1 - 2|v|`. The module derives holomorphy and nonvanishing of the
normalized operators `N(σ, π, s)` from the square-integrable case
(`SquareIntegrableHolomorphy`) and the comparison with refined operators
(`RefinedIntertwiningAtPointStatement`). The source uses the same facts, but the
arrangement here is derived.

## Restricted values

- `restrictedNormalizedValue_unique`: two values at `s` of the restriction of the normalized
  family `N(σ, π, ·)` along a parameter map `θ` are equal. Let the two values come from
  restricted presentations `R`, `R'` of full presentations `P`, `P'`. The points `t` where
  `R`, `R'`, `P` and `P'` (at `θ t`) are all regular form an open dense set. There both
  restricted values equal the full values (`num_eq_smul_value_of_isRestrictionOf`). The full
  values agree because any two normalized presentations have the same cleared numerators
  (`normalizedPresentation_cross_eq`). So the cleared numerators of `R` and `R'` agree near a
  point (`cross_eq_of_eventuallyEq`), hence everywhere, and the values agree at `s`
  (`value_eq_of_cross_eq`).
- `restricted_holomorphic_ne_zero_of_normalized`: let `θ₀` be affine with integer linear
  coefficients and complex constant terms. If `N(σ, π, ·)` is holomorphic at `θ₀ s` and all
  its values there are nonzero, then its restriction along `θ₀` is holomorphic at `s` and all
  values of the restriction at `s` are nonzero. Holomorphy and one value come from
  `isHolomorphicAt_restricted_of_isRegularAt` and `isValueAt_restricted_of_isRegularAt`.
  Every other value equals that one by the previous item.

## The refined parameter

- The refined parameter is the Library's `refinedParameter B S v s`
  (`RefinementInversions`): the parameter `a ↦ s_i + v_{i,l}` on the flattened list of a
  refinement `S`, where `(i, l)` is the block and position of `a`
  (`BlockShape.flattenBlockEquiv`).
- `refinedParameter_neg_one_lt`: suppose `-ε < Re(s_i - s_j)` for `i < j`, and
  `|v_{i,l}| < 1/2` and `ε ≤ 1 - 2|v_{i,l}|` for all `i, l`. Then `a < b` implies
  `-1 < Re(t_a - t_b)` for the refined parameter `t`. In the flattened order, `a < b` means
  that the block of `a` comes first, or that both lie in one block in increasing position
  (`flattenBlockEquiv_lt_iff`). In the first case
  `Re(t_a - t_b) > -ε - |v_a| - |v_b| ≥ -ε - (1 - ε) = -1`. In the second the coarse
  parameters cancel and `Re(t_a - t_b) = v_a - v_b > -1`.

## Coarse holomorphy and nonvanishing

`squareIntegrableRefinement_holomorphic_ne_zero` assumes `RefinedIntertwiningAtPointStatement`,
`NormalizedCocycleStatement` and `TemperedHolomorphyStatement`. Let the blocks `π_i` be
irreducible and admissible and isomorphic to `twistedProductInduced (S i) (δ i) (v i)`, with
every `δ_{i,l}` irreducible, unitarizable and square-integrable. Suppose
`-1 < Re(t_a - t_b)` for all `a < b`, where `t = refinedParameter B S v s`. Then for every `σ`
the operator `N(σ, π, s)` is holomorphic and each of its values is nonzero.

The square-integrable blocks are admissible (`IsSquareIntegrable.isAdmissible`). By
`normalizedHolomorphic_of_neg_one_lt`, the refined operator `N(τ, δ, t)` for the refined
permutation `τ = refinedPermutation B S σ` is holomorphic, since every inversion `(a, b)` has
`a < b`. `RefinedIntertwiningAtPointStatement` then gives holomorphy of the coarse operator
and equivalences `src`, `tgt` with `A'(src f) = tgt(A f)` for the values `A` and `A'` of the
coarse and refined operators. If `A = 0`, then `A' = 0` because `src` is surjective. This
contradicts `normalizedValue_ne_zero_of_neg_one_lt`, which applies because all pairs `a < b`
satisfy the inequality.
