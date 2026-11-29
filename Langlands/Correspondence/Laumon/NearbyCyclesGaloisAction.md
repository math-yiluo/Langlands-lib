# The laws of the arithmetic Galois action on nearby cycles

The module `Langlands.Correspondence.Laumon.NearbyCyclesGaloisAction` proves five laws for
`nearbyCyclesAction`: invertibility, the unit law, the composition law, naturality in the
complex and agreement with the Galois-layer action on inertia. These are the clauses of
`NearbyStalkGaloisStatement` about the nearby cycles of the chart
([statement](NearbyCycles.md)).

## Notation

- `Ψ = (traitNearbyModel ι f).nearbyCycles Λ` is the nearby-cycles functor of the chart and
  `B^nr = strictChartPullback Λ ι f B`.
- `g_σ = strictChartGalois f σ hσ` and `s_σ = strictChartSpecialGalois f σ hσ`.
- `α_σ = (traitNearbyModelGalois f σ hσ).pullbackExchange Λ`, a transformation
  `Ψ ⋙ L(s_σ)^* ⟶ L(g_σ)^* ⋙ Ψ`.
- `c_σ = (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B`, a map
  `L(g_σ)^* B^nr ⟶ B^nr`.

By definition, `nearbyCyclesAction Λ f B σ hσ = α_σ(B^nr) ≫ Ψ(c_σ)`.

## Abstract diagram chases

The section `Abstract` proves the diagram chases for arbitrary categories and functors:
`exchange_eqToHom_aux`, `exchange_unit_aux`, `exchange_comp_aux` and `exchange_naturality_aux`.
It restates them for a map `N = α_P ≫ Ψ(c)` as `nearbyCycles_unit_aux`,
`nearbyCycles_inertia_aux`, `nearbyCycles_comp_aux` and `nearbyCycles_naturality_aux`. In
these restatements the object `P`, the object `Q = Ψ P`, the map `c` and the map `N` are
separate arguments, tied to the rest by equations and heterogeneous equalities. The lemmas
then apply to the definition of `nearbyCyclesAction`, whose objects are written with the
abbreviations `strictChartPullback` and `chartNearbyCycles`.

## Inverses of the scheme automorphisms

- `strictRingGalois_comp_of_eq_one` shows that the identity fixes `ι`.
- `strictRingGalois_inv_comp` shows that `σ⁻¹` fixes `ι` when `σ` does.
- `isIso_strictChartGalois` and `isIso_traitNearbyGenericGalois` give inverses by the maps
  of `σ⁻¹`, using the `_mul` and `_one` laws of `NearbyCyclesGaloisChart`.

## Models

- `pullbackExchange_app_eq_of_eq_id_of_eq` extends `pullbackExchange_app_eq_of_eq_id` to
  two equal models and heterogeneously equal components.
- `autAction_spec` is the defining property of `NearbyCyclesModel.Hom.autAction`
  (weil-conjectures `SixFunctors.NearbyCycles.AutAction`) for a morphism of models `σ` over
  the identities: `I'(Ψ A) ≫ σ.autAction A = α_σ(A) ≫ Ψ(I(A))`, with `I` and `I'` the
  isomorphisms `leftDerivedUpperStarId`.

## The five laws

- `isIso_nearbyCyclesAction`: the total and generic components of
  `traitNearbyModelGalois f σ hσ` are isomorphisms. Hence `α_σ` is an isomorphism by
  `NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso`
  (`SixFunctors.NearbyCycles.Exchange`), and `Ψ(c_σ)` is an isomorphism.
- `nearbyCyclesAction_one`: the action of `1` is `eqToHom ≫ leftDerivedUpperStarId.hom`.
  `pullbackExchange_app_eq_of_eq_id` compares `α_1` with the exchange of
  `NearbyCyclesModel.Hom.id`, which `NearbyCyclesModel.Hom.id_pullbackExchange_app`
  (`SixFunctors.NearbyCycles.ExchangeId`) computes from the identity isomorphisms. Then
  `eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app` identifies `c_1`, and
  `nearbyCycles_unit_aux` concludes.
- `nearbyCyclesAction_mul`: the action of `σ * σ'` is
  `(leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul ..)).hom.app _ ≫
  L(s_σ)^*(action of σ') ≫ action of σ`. The composition law of the exchanges is
  `NearbyCyclesModel.Hom.pullbackExchange_comp_app_of_eq` (`SixFunctors.NearbyCycles.HomComp`),
  applied with the `_mul` laws of `NearbyCyclesGaloisChart`. The associativity of the maps
  `c` is `leftDerivedUpperStarCompOfEq_inv_app_assoc_of_heq`. `nearbyCycles_comp_aux`
  combines the two.
- `nearbyCyclesAction_naturality`: naturality in `B` follows from the naturality of `α_σ` and of
  the composition isomorphism (`nearbyCycles_naturality_aux`).
- `nearbyCyclesAction_of_mem_fixingSubgroup`: for `σ` in the inertia subgroup, the action is
  `eqToHom ≫ leftDerivedUpperStarId.hom ≫ galoisLayerAction (inertiaGalois σ hI) B^nr`.
  `NearbyCyclesModel.galoisLayerAction` is the `autAction` of the morphism of models
  `NearbyCyclesModel.galoisLayerAut` (`SixFunctors.NearbyCycles.GaloisAction`) of
  `strictChartModel ι f`, whose Galois layer is `traitNearbyModel ι f` by definition. Its
  total component is the identity, which `g_σ` equals by
  `strictChartGalois_of_mem_fixingSubgroup`. Its generic component is
  `traitNearbyGenericGalois f σ hσ`, by `traitNearbyGenericGalois_eq_pullbackAction`. So
  `pullbackExchange_app_eq_of_eq_id_of_eq` compares the two exchanges, and `autAction_spec`
  and `nearbyCycles_inertia_aux` conclude.

The weil-conjectures modules cited are at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
