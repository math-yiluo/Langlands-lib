# Equivariance of the specified product Moy–Prasad comparison

This module proves `MoyPrasadProductEquivarianceStatement` (module
`KPMoyPrasadProductEquivariance`) at every universe `u`, as the theorem
`moyPrasadProductEquivariance`. The statement is the equivariance part of
Kaletha–Prasad, Theorem 13.5.1 (2), for the product comparison of
alternative (1), in the weakly induced case. The book states this
equivariance in §13.5. The proof here does not follow the printed argument.
It reduces to the congruence range by a tamely ramified base change.

The statement has three clauses.

1. `UnramifiedMoyPrasadProductEquivarianceStatement`: over `K = F^ur`, let
   `θ` be an automorphism of `H` that carries the point `x` of the building
   data `B` to the point `x'` of `B'`. Then `θ` carries the depth-`r` and
   depth-`s` subgroups and Lie lattices at `x` onto those at `x'`, and it
   commutes with the specified product comparisons `φ`, `φ'` at depths
   `(r, s)`, for all `0 < r ≤ s ≤ 2r`. This is
   `unramifiedMoyPrasadProductEquivariance`.
2. `UnramifiedMoyPrasadProductGaloisStatement`, equivariance under the Galois
   action on coefficients. The Library proves it as
   `unramifiedMoyPrasadProductGalois` (module `KPMoyPrasadProductGaloisProof`),
   and this module uses that theorem.
3. `BaseMoyPrasadProductEquivarianceStatement`, the form over `F`, assuming
   the transport of rational automorphisms to the lifted apartment points
   (`MoyPrasadUnramifiedLiftTransportStatement`). This is
   `UnramifiedMoyPrasadProductEquivarianceStatement.base`, which derives it
   from clause 1.

## Clause 1: the route

The Library proves the commutation for depths in `MoyPrasadCongruenceRange`
(`unramifiedMoyPrasadProductCongruenceRange`). For general `(r, s)` the
proof passes to the maximal unramified field `K' = L^ur` of a tamely
ramified extension `L/F` of large ramification index `e`. There the depths
`e·r`, `e·s` can be moved into the congruence range. The commutation then
descends to `K` through the conditional theorem
`BuildingData.productHom_commutes_of_tameBaseChange` (module
`TameDescent.RamifiedProductEquivarianceDescent`). This module chooses the
data and checks every hypothesis of that theorem.

### Choice of the extension

`unramifiedMoyPrasadProductEquivariance` proceeds as follows.

1. The two group and Lie lattice equalities follow from
   `BuildingData.map_minimalCongruentMoyPrasad_of_mapsPoint` and
   `BuildingData.map_moyPrasadDepthLie_of_mapsPoint`.
2. Choose finite Galois splitting fields `E`, `E'` of the two centralizer
   tori (`LocalTorusSplittingData`). Weak inducedness supplies finite tame
   extensions `M`, `M'` over which these tori become induced. Put
   `d = [E:K]·[E':K]·[M:K]·[M':K]`.
3. `moyPrasadIntegralDepthWindow` gives a bound `E₀` such that every
   `e ≥ E₀` has integers `0 < n ≤ m ≤ 2n` with `(n, m)` in the congruence
   range, `n/e ≤ r` and `m/e ≤ s`. The depth subgroups and Lie lattices are
   constant on `[n/e, r]` and `[m/e, s]`.
4. `exists_large_tame_odd_coprime` gives such an `e ≥ E₀` that the residue
   characteristic `p` does not divide and that is prime to `d`.
5. `tameRadicalLocalExtension` gives `L = F(β)` with `β^e` a uniformizer of
   `F`, of degree and ramification index `e`. Then
   `maximalUnramifiedRadical` shows that `K'/K` is Galois of degree `e`.
   Here `K → K'` is the map `inertiaFixedFieldMap` induced by an isomorphism
   `j : F^sep ≃ L^sep` over `L`.
6. So `[K':K] = e` is prime to `p`, and is therefore a unit in the valuation
   ring of `K'` (`isUnit_natCast_of_not_dvd`). It is prime to each factor of
   `d`. The normalized order of `K'` is invariant under `Gal(K'/K)`
   (`inertiaFixedFieldMap_order_galois`).

### Assembly

`BuildingData.productHom_commutes_of_tameFields` takes these field data and
supplies the remaining hypotheses of
`BuildingData.productHom_commutes_of_tameBaseChange`:

- Base-changed building data `R`, `R'` over `K'` exist
  (`exists_baseChange_of_coprime`). The base-changed maximal split torus
  stays maximal split because `[K':K]` is prime to `[E:K]`
  (`isMaximalSplitTorus_baseChange_of_coprime`). An integer apartment comes
  from `quasiSplitIntegerApartmentExistence`.
- The base-changed centralizer tori are weakly induced
  (`isWeaklyInducedTorus_baseChange`), because `[K':K]` is prime to `[M:K]`.
- The induced tori of the weakly induced factorizations
  (`nonemptyWeaklyInducedFactorization`) stay induced over `K'`
  (`isInducedTorus_baseChange_maximalUnramified`). A finite Galois splitting
  field `N` inside `F^sep` and `K'` both embed in the field generated over
  `K'` by the image of `N` under `j` (`transportedCompositum`). The Library's
  `inducedCommonSplitting` then applies.
- `IntegerValuation.exists_mulDepth_apartment_comparison` gives maps from
  the apartments of `B`, `B'` to those of `R`, `R'`. They multiply depths by
  `e` and are compatible with the root filtrations. On points of `B'` the map
  is injective.
- The image `y'` of `x'` is fixed by `Gal(K'/K)`. The Galois action
  preserves the apartment of `R'`
  (`IntegerValuation.IsOmegaCompatible.galoisStable_of_centralizerDatum`). It
  is compatible with restriction (`RootFunctionFamily.fieldRestrict_galoisAction`),
  and injectivity then gives the claim.
- The base change of `θ` carries the image of `x` to `y'`
  (`IntegerValuationBuildingData.automorphismMapsPoint_baseChangeData`).

In this argument `n ≤ e·r` and `m ≤ e·s` follow from `n/e ≤ r` and
`m/e ≤ s`. The window at `[m/e, s]` gives the equality of the depth-`m/e`
and depth-`s` subgroups of `B'` at `x'`.

## Clause 3

`UnramifiedMoyPrasadProductEquivarianceStatement.base` proceeds as
`UnramifiedMoyPrasadProductCongruenceRangeStatement.base` does, with no
range hypothesis. The lift transport statement carries `θ` to the chosen
apartment lift. `ParahoricBuildingData.moyPrasadEquivariantAt_of_productInLift`
reduces equivariance over `F` to the commutation of the product
comparisons at the lifted points, and clause 1 supplies that commutation.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*,
  Cambridge University Press, 2023: §13.5 and Theorem 13.5.1 (the Moy–Prasad
  isomorphism and its equivariance); Definition B.6.2 (weakly induced tori).

The tame base change route is not in the book. Its inputs are the results
named above, from the modules `TameDescent.RadicalExtension` and
`TameDescent.MaximalUnramifiedRadical` (the radical extension),
`TameDescent.RamifiedBaseChangeData` (base change of coprime degree) and
`TameDescent.RamifiedProductEquivarianceDescent` (the descent theorem).
