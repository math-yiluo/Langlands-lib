# The lift of a simple root group in the Borel intertwining integrand

Module `Langlands.Covering.GenuineBorelSimpleRootLift`, namespace
`Langlands.Covering.GenuineAutomorphic`.

The Borel intertwining integrand of `GenuineBorelConstantTerm.lean`,
`borelIntertwiningIntegrand U w f g Y = f(s(P_w)⁻¹ ñ(Y) g)`, uses the coordinates
`Y : permutationInversions r w⁻¹ → 𝔸_K` and the column section
`ñ(Y) = borelUnipotentLift U (weylInversionMatrix w Y)`. That section is a product of the
lifts of the columns through the block radical lifts of `U`, in decreasing order. This
module makes no claim about it for general `w`. It treats a simple
reflection `s_{k k'}` with `k' = k + 1`. Its only inversion is `(k, k')`
(`permutationInversions_adjacentSwap`), so the coordinates form the root group of `(k, k')`.
There the section is a homomorphism, and translating the coordinates is right
multiplication by the lifted root group.

## Definitions

- `borelSimpleRootLift U hk`: the monoid homomorphism
  `Multiplicative (permutationInversions r (s_{k k'})⁻¹ → 𝔸_K) →* E` given by
  `Y ↦ borelUnipotentLift U (weylInversionMatrix (s_{k k'}) Y)`.
  `borelSimpleRootLift_apply` unfolds it.

## Results

- `list_prod_ofFn_eq_of_eq_one`: in a monoid, the product of a list `f 0, …, f (n-1)` in
  which every factor but `f j₀` is `1` equals `f j₀`. Commutativity is not needed.
- `borelColumnBlock_add`, `borelColumnBlock_eq_zero`: the column block of `X + Y` is the
  sum of the column blocks, and the column block of a vanishing column is `0`.
- `weylInversionMatrix_add`, `weylInversionMatrix_zero`: the matrix of the inversion
  coordinates is additive in the coordinates.
- `weylInversionMatrix_simpleReflection_of_ne`: for `s_{k k'}`, that matrix vanishes
  outside column `k'`.
- `borelColumnLift_add`, `borelColumnLift_eq_one`: the lift of one column sends sums of
  matrices to products, because the block radical lifts of `U` are homomorphisms. It is
  `1` on a vanishing column.
- `borelUnipotentLift_eq_borelColumnLift`: if `X` vanishes outside column `j₀`, then
  `borelUnipotentLift U X` is the lift of column `j₀`, since all other factors of the
  product are `1`.
- `borelUnipotentLift_add_of_column`: for matrices `X`, `Y` supported in one column,
  `borelUnipotentLift U (X + Y)` is the product of the lifts.
- `borelIntertwiningIntegrand_simpleReflection_add`: for `s_{k k'}`,
  `borelIntertwiningIntegrand U (s_{k k'}) f g (Y + Z) = f(s(P_w)⁻¹ ñ(Y) ñ(Z) g)`.

The last statement links translations of the coordinates to right translations. Take
`g = 1`, the general case being the integral of the right translate of `f` by `g`.
Consider the cells of the coordinate space given by translates of the families that are
integral outside a finite set of places. If `f` is right invariant under the elements
`ñ(Z)` for the coordinate families `Z` with an integral component at a place `v` and `0`
elsewhere, the statement shows that the integrand is unchanged when such a `Z` is added
to the coordinates. On each cell it therefore depends only on the class of the
component at `v` and on the components away from `v`. A pointwise law
`F(y_v + Z) = c(y) F(Z)` for the integrand `F` on these cells needs in addition a
factorization of `f` at `v`, as for the factorizable sections of Proposition II.1.2,
which this module does not provide. This module does not prove such an invariance
either. For general Weyl elements the reduction to simple reflections
uses the length-additive composition of intertwining
operators (Kazhdan and Patterson, *Metaplectic forms*, §I.2, printed pp. 62–65, and
Proposition II.1.2, printed p. 110).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
