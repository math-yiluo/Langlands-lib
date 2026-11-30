# Point-to-Lie maps of a multipliable root group

Lean module: `Langlands.Geometry.Building.MultipliableRootPointLie`, namespace
`Langlands.Geometry.Building.ParahoricBuildingData`.

For `P : ParahoricBuildingData G` satisfying the apartment axioms and a relative root `a` with
`2a` a relative root, the module defines two maps `G(F) → Lie(G)`:

- `doubleRootPointLie hP α h2a`: on `U_{2a}(F)`, the point-to-Lie identification of the vector
  group `U_{2a}`. This is `rootPointLie` (module `RootGroupPointLie`) of the relative root `2a`,
  which has no higher multiples.
- `rootQuotientPointLie hP α h2a`: on `U_a(F)`, the image in the rational points of the quotient
  `U_a/U_{2a}`, followed by the identification `rootQuotientPointLieEquiv` of these points with
  the weight space `𝔤_a` (module `RootQuotientLieEquiv`). It is `0` off `U_a(F)`.

It proves the properties these maps need in `multipliableRootBlock_hasMoyPrasadQuotientIso`
(module `MultipliableRootBlockCentralSplitting`): `rootQuotientPointLie` is additive on
`U_a(F)` with kernel `U_{2a}(F)`, `doubleRootPointLie` is additive and injective on
`U_{2a}(F)`, and the values of the two maps are disjoint.

Both maps are Library constructions, for the quotient direction `𝔤_a` and the doubled-root
direction `𝔤_{2a}` respectively. In Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
the two corresponding lattice summands of the Lie algebra of a root group model over the maximal
unramified extension are compared in §C.5.4 (printed pp. 705–706). The Library's proof of the
multipliable root-block isomorphism (module `KPMultipliableRootBlockIsomorphismProof`) uses
`doubleRootPointLie` for the doubled-root summand, but for the quotient summand it uses the
chart map `MultipliableRootChart.quotientPointLie` (module `MultipliableRootChartLie`) rather
than `rootQuotientPointLie`. The map `rootQuotientPointLie` satisfies the same abstract
properties (`isQuotientPointLie_rootQuotientPointLie`, module `MultipliableRootBlockLie`).

## Relative roots

- `nsmul_not_mem_relativeRoots_of_three_le`: under the apartment axioms no multiple `n • a`
  with `n ≥ 3` is a relative root (`KPApartmentData.root_multiple_eq_one_or_two`).
- `doubleRelativeRoot α h2a`: `2a` as a relative root. `hasNoHigherRoots_doubleRelativeRoot`
  says it has no higher multiples among the relative roots.
- `rootQuotientDatum hP α h2a`: the quotient `U_a/U_{2a}` with its commutator pairing, chosen
  from `RelativeRoot.doubleRootCommutatorPairing` for the root group representatives of `P`.
  `rootQuotientDatum_isAffineHom_V` says the quotient is affine.

## The quotient map

- `rootQuotientPointLieEquiv hP α h2a`: rational points of `U_a/U_{2a}` ≃ `𝔤_a`.
- `rootQuotientPointLie_map`: the value at the image of a point `u` of `U_a`.
- `rootQuotientPointLie_mul`: additivity on `U_a(F)`.
- `rationalPoints_map_q_eq_one_iff`, `rootQuotientPointLie_eq_zero_iff`: on `U_a(F)` the map
  vanishes exactly on `U_{2a}(F)`, the kernel of `U_a → U_a/U_{2a}`.
- `rootQuotientPointLie_mem_weightSpace`: its values lie in `𝔤_a`.

## The doubled root map and disjointness

- `doubleRootPointLie_mem_positiveWeightSpan`: the values of `doubleRootPointLie` lie in the
  span of the weight spaces of the positive multiples of `2a`.
- `doubleRootPointLie_eq_zero_of_add_eq_zero`: if a value of `rootQuotientPointLie` plus a value
  of `doubleRootPointLie` is zero, the second value is zero. The first value lies in `𝔤_a`, and
  `𝔤_a` meets the span of the weight spaces of the multiples of `2a` only in `0`
  (`RelativeRoot.eq_zero_of_mem_weightSpace_of_mem_positiveWeightSpan_two_smul`).
