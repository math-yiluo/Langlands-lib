# Shift comparison of the chosen vanishing cycles compatible with the arithmetic action

The module `Langlands.Correspondence.Laumon.ChartVanishingShiftProof` proves
`ChartVanishingShiftStatement` (module
[`ChartVanishingShiftStatement`](ChartVanishingShiftStatement.md)) as the theorem
`Langlands.Henniart.Laumon.chartVanishingShift`, in every universe `u`.

## Statement

For a strict chart `f : X ⟶ Spec A` over `ι : A →+* endStrictRing k`, a complex `B` on `X` and an
even `n`, there is `θ : Φ((B^nr)[n]) ⟶ Φ(B^nr)[n]` with `IsChartVanishingShift` (an isomorphism,
and the third component of a morphism from the vanishing-cycles triangle of `(B^nr)[n]` to the
shift of that of `B^nr` with first two components the shift compatibilities of `Li^*` and of the
nearby cycles, `chartNearbyShiftIso`), such that for every `σ` fixing `ι`,
`L(s_σ)^* (Φ(cs) ≫ θ) ≫ (shift compatibility of L(s_σ)^*) ≫ act(B)[n] = act(B[n]) ≫ Φ(cs) ≫ θ`,
where `cs : (B[n])^nr ⟶ (B^nr)[n]` is the shift compatibility of the pullback along the projection
of the strict chart and `act` is the action transported from the functorial specialization cone.

## The comparison

The cone triangles of specialization `chartConeTriangle Λ f` are the derived cone triangles of the
whiskered unit of the adjunction `Lj^* ⊣ Rj_*` of the nearby-cycles model `traitNearbyModel ι f`.
`chartConeTriangleShiftIso Λ f n` is their shift isomorphism
`Langlands.DerivedCone.derivedConeTriangleShiftIso` (module
`Langlands.CategoryTheory.DerivedConeTriangleShift`). The comparison is

`chartVanishingShiftMap Λ f n K = FunctorialCone.shiftTransport … ((chartConeTriangleShiftIso Λ f n).hom.app K)`,

the third component of this isomorphism conjugated by the comparison isomorphisms of the
functorial specialization cone `chartSpecializationCone` (module
`Langlands.CategoryTheory.FunctorialConeShift`), and the theorem takes
`θ = chartVanishingShiftMap Λ f n (B^nr)`.

## Proof

**Clause 1** (`isChartVanishingShift_chartVanishingShiftMap`). The map is an isomorphism by
`FunctorialCone.isIso_shiftTransport`. The morphism of triangles is given by
`FunctorialCone.exists_triangleHom_shiftTransport`, which needs the first two components of the
shift isomorphism under the identifications `chartConeTriangleπ₁Iso` and `chartConeTriangleπ₂Iso`:

- `chartConeTriangleShiftIso_hom₁`: the first component is the shift compatibility of `Li^*`, an
  instance of `unitConeπ₁Iso_shift` (module `Langlands.CategoryTheory.DerivedUnitConeShift`).
- `chartConeTriangleShiftIso_hom₂`: for even `n`, the second component is `chartNearbyShiftIso`,
  an instance of `unitConeπ₂Iso_shift` with the derived adjunction
  `derivedUpperStarLowerStarAdjunction Λ j`, whose counit compatibility is
  `Adjunction.derivedε_fac_app`. The shift compatibility of `Lj^* ⋙ Rj_* ⋙ Li^*` given there is
  `chartNearbyShiftIso` by `chartNearbyShiftIso_hom_eq`: the latter is built from the shift
  compatibility of `Lε^*`, and the two maps `ε` and `j` of the nearby-cycles model agree
  definitionally; the proof compares the two shift compatibilities with `app_heq_of_heq`.

**Clause 2** (`chartVanishingShiftMap_action`). This is
`FunctorialCone.shiftTransport_action` with `Ls = L(s_σ)^*`, `Lg = L(M_σ.total)^*` for the
automorphism `M_σ = traitNearbyModelGalois f σ hσ` of the nearby-cycles model, the exchange
`chartExchange Λ f σ hσ`, `cs` as above, and the maps `c`, `c'` given by the composition
isomorphisms `leftDerivedUpperStarCompOfEq` of the factorization
`strictChartGalois ≫ strictChartProjection = strictChartProjection` at `B` and at `B[n]` (as in
`chartActTriangle`). Its two hypotheses are:

- `hEx`, the compatibility of the shift isomorphism with the exchange on third components:
  `Langlands.DerivedCone.derivedConeTriangleExchange_shift_hom₃` for the exchange data of
  `genExchange`.
- `hc : c' ≫ cs = Lg(cs) ≫ (shift compatibility of Lg) ≫ c[n]`, the shift compatibility
  (`NatTrans.shift_app_comm`) of the inverse composition isomorphism, which commutes with the shifts
  by `commShift_leftDerivedUpperStarCompOfEq_inv` (after `subst`, Mathlib's
  `NatTrans.CommShift.of_iso_inv` for `leftDerivedUpperStarComp`). The shift compatibilities of
  `L(M_σ.total)^*` and of `L(strictChartGalois f σ hσ)^*` are compared with `app_heq_of_heq`.

The statement's actions are `transportHom` of `(chartActTriangle …).hom₃`, which is the
`exchangeTriangle` of `chartExchange` at `c`, so the conclusion of `shiftTransport_action` is the
second clause.

## Origin

The vanishing cycles functor commutes with shifts compatibly with the Galois action (SGA 7 XIII
(1.4.2)–(1.4.2.2) and (2.1.2)), because every functor in its construction does. Here the vanishing
cycles are chosen third vertices, and the comparison is obtained from the shift isomorphism of the
functorial cone triangles of the specialization unit, built on K-injective complexes. Laumon 1987,
Lemme (2.4.2.1), uses this compatibility for the shift `[2]`.
