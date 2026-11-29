# Multiplicativity of the Galois automorphisms of the strict chart

The module `Langlands.Correspondence.Laumon.NearbyCyclesGaloisChart` proves that the ring and
scheme maps through which `σ ∈ Gal(Ω_s/K')` (in Lean `Gal(endGenericClosure k/endField k)`)
acts on the strict chart satisfy the unit and multiplication laws of a group action. The maps
are the ones of the geometric fibre diagram in
[Nearby cycles on the strict target trait](NearbyCycles.md). They give the transport of
structure of SGA 7 XIII, (1.3.2.2), p. 94, on the chart over the pointed strict henselization.

For `σ` in the inertia subgroup, the fixing subgroup of `endUnramifiedField k`, the module
also proves that `σ` acts by the identity on the strict trait `S^nr`, on its unramified
generic point `Spec K^nr` and its residue point `Spec R^nr/(t)`, and on the strict chart
`X^nr`, its unramified generic fibre and its special fibre. It proves no such law on
`Spec Ω_s`. There `σ` acts by `Spec.map` of the full automorphism `σ.toRingHom`. In general
this map is not the identity for an inertia element: inertia acts on the prime-to-`p` roots
of a uniformizer (Laumon 1987, (2.1.1), p. 151). On the geometric generic fibre, the module
identifies the induced map with the pullback action of `inertiaGalois σ hI ∈ Gal(Ω_s/K^nr)`
(see the last section).

## Rings

For the restrictions `unramifiedGalois`, `strictRingGalois` and `strictResidueGalois` of `σ`
to `K^nr`, `R^nr` and `R^nr/(t)`, the module proves three laws:

- `_mul`: `g (σ * τ) = (g σ).comp (g τ)`;
- `_one`: `g 1 = RingHom.id _`;
- `_of_mem_fixingSubgroup`: `g σ = RingHom.id _` for `σ` in the inertia subgroup.

On `K^nr` and `R^nr` the maps are restrictions of `σ` to subrings, so the laws hold
elementwise by `RingHom.ext` and `Subtype.ext`. On the residue ring they follow from
`Ideal.Quotient.ringHom_ext`. In the inertia case this uses `strictResidueGalois_comp` and
the law for `strictRingGalois`.

## Schemes

`Spec` reverses composition, so the scheme laws read `G σ ≫ G τ = G (σ * τ)` and
`G 1 = 𝟙 _`. The module proves these two laws for all of the following maps:

- `strictTraitGalois` on `S^nr`, and `Spec.map` of `unramifiedGalois`, `strictResidueGalois`
  and `σ.toRingHom` (`strictTraitGalois_mul`, `strictTraitGalois_one`,
  `specUnramifiedGalois_mul`, `specUnramifiedGalois_one`, `specStrictResidueGalois_mul`,
  `specStrictResidueGalois_one`, `specGalois_mul`, `specGalois_one`). These follow from
  `Spec.map_comp`, `CommRingCat.ofHom_comp` and the ring laws.
- the maps of fibre products `strictChartGalois` (on `X^nr`), `strictChartGenericGalois`
  (on the generic fibre over `Spec K^nr`), `strictChartSpecialGalois` (on the special fibre
  over `Spec R^nr/(t)`) and `traitNearbyGenericGalois` (on the geometric generic fibre over
  `Spec Ω_s`). These maps are `pullback.map`s, and each law follows componentwise by
  `pullback.hom_ext` from the laws of the components.

For `σ` in the inertia subgroup, the law `G σ = 𝟙 _` is proved only for the maps whose
components are all identities on inertia: `strictTraitGalois_of_mem_fixingSubgroup`,
`specUnramifiedGalois_of_mem_fixingSubgroup`, `specStrictResidueGalois_of_mem_fixingSubgroup`,
`strictChartGalois_of_mem_fixingSubgroup`, `strictChartGenericGalois_of_mem_fixingSubgroup`
and `strictChartSpecialGalois_of_mem_fixingSubgroup`. They follow from the ring laws on
inertia, and from `pullback.hom_ext` for the fibre products.

The hypotheses `(strictRingGalois σ).comp ι = ι` that the chart maps take are arguments of
the lemmas, with separate hypotheses for `σ`, `τ` and `σ * τ` (or `1`).

## The geometric generic fibre on inertia

`traitNearbyGenericGalois f σ hσ` is the `pullback.map` of `strictChartGenericGalois f σ hσ`
and `Spec.map (CommRingCat.ofHom σ.toRingHom)` over `Spec.map` of `unramifiedGalois σ`.
For `σ` in the inertia subgroup, `traitNearbyGenericGalois_eq_pullbackAction` identifies it
with
`ProEtale.pullbackAction (strictChartGenericPoint ι f) _ specGaloisAction_comp (inertiaGalois σ hI)`,
the action of `inertiaGalois σ hI` on the fibre product of the generic fibre over `K^nr`
with `Spec Ω_s`. The two components are compared by `ProEtale.pullbackAction_fst` and
`ProEtale.pullbackAction_snd` from `WeilConjectures.AlgebraicGeometry.GaloisFieldCover`
(weil-conjectures commit `a25955cde4f85f67bef3149a6efc3efe20c22132`). On the first
component, the generic fibre over `K^nr`, both maps are the identity, by
`strictChartGenericGalois_of_mem_fixingSubgroup`. On the second component, `Spec Ω_s`,
both maps are `Spec.map` of the automorphism `σ` of `Ω_s`, and they agree by `rfl`.
