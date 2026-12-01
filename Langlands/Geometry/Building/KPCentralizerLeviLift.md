# Special-torus lifts of `Z` from special-torus lifts of `G`

Module `Langlands.Geometry.Building.KPCentralizerLeviLift`.
All declarations are in namespace `Langlands.Geometry.Building.ParahoricBuildingData`, at an
arbitrary universe `u`.

## Setting

`F` is a nonarchimedean local field and `K = UnramifiedClosure F`. `P : ParahoricBuildingData G`
consists of building data over `F` for a connected reductive group `G`, with maximal split torus
`S`, centralizer `j : Z → G` of `S`, and apartment points `y`.
`PZ = P.centralizerParahoricBuilding` is the building data of `(Z, S)` (module
`KPMinimalCongruentCentralizer`), and `x₀ = P.centralizerBuildingPoint` is a point of its
apartment.
A special torus `t : P.UnramifiedComparisonTorus` is an `F`-torus `T → G` containing `S` with
`T_K` a maximal split torus of `G_K`. A lift `LG : t.ApartmentLift` (module
`KPUnramifiedApartmentLift`) consists of an apartment class over `K` satisfying V 6 with a
centralizer datum, and a map `LG.e` from the apartment of `P` to its apartment, with values
fixed by `Gal(K/F)` and compatible with field restriction and with `N_G(S)(F)`.
`LG.buildingData` is the resulting building data of `G_K`. Its centralizer datum consists of a
group `C` with a closed embedding `C → G_K` representing the centralizer `C = Z_{G_K}(T_K)`;
it is a torus (`centralizer_isTorus`). The standard and minimal congruent torus filtrations of
`LG.buildingData` are families of subgroups of `C(K)`. In contrast, `Z(K)` denotes the
`K`-points of the Levi `Z_K`, the base change of `Z`, and `j_K : Z_K → G_K` is the base change
of `j`.

The groups `Z(F)_r = P.minimalCongruentCentralizerPoints r` (module
`KPMinimalCongruentCentralizer`) are the preimages in `Z(F)` of the minimal congruent
Moy–Prasad groups `Z(K)ᵐᶜ_{L.e x₀, r}` of a chosen lift `L` of the building of `Z`.

## Main definitions

- `UnramifiedComparisonTorus.centralizerFactor`: the factorization `T → Z` of `T → G`. It
  exists because `T` is commutative and contains `S`, so `T ⊆ Z_G(S)`.
- `UnramifiedComparisonTorus.toCentralizer`: `t` viewed as a special torus of `PZ`, with the
  same torus `T` and the same map `S → T`. Its base change is a maximal split torus of `Z_K`,
  because `T_K → Z_K → G_K` is one in `G_K`
  (`centralizerFactor_isMaximalSplitTorus`).
- `UnramifiedComparisonTorus.leviCocharacter ξ`: a cocharacter `ξ` of `S`, base changed to `K`
  and composed with `S_K → T_K`.
- `genericCocharacter`: a chosen generic cocharacter of `S`, that is, one with nonzero pairing
  with every relative root.
- `ApartmentLift.withApartment`: a lift with its apartment class replaced by an equal class and
  its centralizer datum replaced by one for which V 6 holds. The lifted points keep their root
  functions.
- `ApartmentLift.centralizerLeviData LG`: the building data of `Z_K` over `K` given by
  `leviBuildingData` (module `KPLeviRestrictedBuildingData`) for `LG.buildingData`, the Levi
  `Z_K → G_K` and the cocharacter `leviCocharacter genericCocharacter`.
- `ApartmentLift.centralizerLift LG : t.toCentralizer.ApartmentLift`: the lift of the building
  of `Z` on the torus `T` whose apartment class and centralizer datum are those of
  `centralizerLeviData LG`. The other fields (the point map, its Galois fixedness, field
  restriction and normalizer compatibility) come from some lift of `PZ` on
  `t.toCentralizer`; the two apartment classes are equal.

## Main results

- `centralizer_j_mono`, `UnramifiedComparisonTorus.range_iT_le_torusCentralizer`,
  `centralizerFactor_comp`, `groupHom_f_comp_centralizerFactor`,
  `centralizerFactor_isClosedSubgroup`, `centralizerFactor_isMaximalSplitTorus`,
  `toCentralizer_upstairsInclusion_comp`: the properties of the factorization that make
  `toCentralizer` a special torus of `PZ`, and `T_K → Z_K → G_K = T_K → G_K`.
- `UnramifiedComparisonTorus.nonempty_apartmentLift`: every special torus of `P` admits an
  apartment lift. The proof is that of `exists_unramifiedApartmentLift` (module
  `KPUnramifiedApartmentLift`), applied to the given special torus instead of one supplied by
  `SpecialTorusExistenceStatement`, with the descent input `unramifiedValuationDescent`.
- `groupHom_leviCocharacter_comp`,
  `isRepresentedBy_dynamicCentralizer_leviCocharacter`: for a generic cocharacter `ξ` of `S`,
  the dynamic centralizer of `ξ` in `G_K`, read through `T_K`, is represented by
  `Z_K → G_K`.
- `exists_isGenericCocharacter`, `genericCocharacter_isGeneric`: `S` has a generic
  cocharacter.
- `centralizer_baseChange_isConnectedReductive`: `Z_K` is connected reductive.
- `ApartmentLift.leviRestricted_galois_fixed`: the Levi restriction to `Z_K` of the root
  functions of `LG.e y` is fixed by `Gal(K/F)`.
- `ApartmentLift.centralizerLift_e_val`: for every `y`, the point `centralizerLift.e x₀` has as
  root functions the Levi restriction of those of `LG.e y`.
- `ApartmentLift.comap_centralizer_moyPrasadWith`: let `Zf` be a family of subgroups of `C(K)`,
  where `C` is the centralizer torus of `LG.buildingData`, such that `moyPrasadWith Zf`
  satisfies the Levi intersection at `LG.e y` and `r` for every `ν`. Then
  `j⁻¹(ι⁻¹(moyPrasadWith Zf (LG.e y) r))` equals the preimage in `Z(F)` of
  `moyPrasadWith Zf (centralizerLift.e x₀) r` of the centralizer lift. Here `ι` is
  `rationalExtend F K G`, and on the right the preimage is taken under `rationalExtend F K Z`.
- `ApartmentLift.comap_centralizer_moyPrasad`: the same for the standard groups `G(K)_{x,r}`
  (`moyPrasad`).
- `ApartmentLift.comap_centralizer_minimalCongruentMoyPrasad`: the same for the minimal
  congruent groups `G(K)ᵐᶜ_{x,r}` (`minimalCongruentMoyPrasad`).
- `ApartmentLift.comap_centralizer_minimalCongruentMoyPrasad_eq`: for every special-torus lift
  `LG` of the building of `G`, every `y` and every `r`,
  `j⁻¹(ι⁻¹(G(K)ᵐᶜ_{LG.e y, r})) = Z(F)_r`.

## Proofs

**The centralizer lift.** `nonempty_apartmentLift` gives a lift `L'` of `PZ` on
`t.toCentralizer`. The class of `L'` and the class of `centralizerLeviData LG` are both
apartment classes for the maximal split torus `T_K` of the connected reductive group `Z_K`, and
each satisfies V 6 with some centralizer datum. So they are equal by
`IntegerValuation.IsOmegaCompatible.eq_of_isMaximalSplitTorus_of_centralizers` (module
`ApartmentClassGaloisComparison`). `withApartment` then replaces the class and centralizer
datum of `L'` by those of `centralizerLeviData LG`. Its building data is therefore the Levi
building data of `LG.buildingData`: a building data of `Z_K`, whose centralizer datum has the
same torus `C = Z_{G_K}(T_K)` as `LG.buildingData`, with the inclusion `C → G_K` factored
through `j_K`. Through this factor `C` also represents `Z_{Z_K}(T_K)`. In particular both
building data have the same minimal congruent and standard torus filtrations, which are families
of subgroups of `C(K)`. The groups of the centralizer lift, built from these families, are
subgroups of `Z(K)`.

**The point of the centralizer lift.** By `galoisAction_apply`, `σ` acts on root functions by
`(σ φ)(a, m) = φ(σ⁻¹ a, σ⁻¹ m)`. For a root `a` of `(Z_K, T_K)`, the root `σ⁻¹ a` is again a
root (`mem_roots_galois_iff`). Galois conjugation commutes with `Z_K → G_K` on points
(`rationalConjugate_map`). So the restricted function at `(σ⁻¹ a, σ⁻¹ m)` is the value of
`LG.e y` at `(σ⁻¹ a, σ⁻¹ j(m))`, and this equals its value at `(a, j(m))` since `LG.e y` is
Galois fixed (`LG.fixed`). At non-roots both functions are `⊤`. So the restriction of `LG.e y`
is a Galois-fixed point of the apartment of the centralizer lift. It is a point of that
apartment because the class is the Levi restriction. By `centralizerLift_eq_e_of_fixed`
(module `KPCentralizerApartmentLiftComparison`), the only Galois-fixed point there is
`centralizerLift.e x₀`.

**Centralizer restriction.** `comap_moyPrasadWith_eq_leviBuildingData_of_val` (module
`KPLeviRestrictedBuildingData`) with `x = LG.e y` and `x' = centralizerLift.e x₀`
(`centralizerLift_e_val`) gives
`(moyPrasadWith Zf (LG.e y) r).comap j_K = moyPrasadWith Zf (centralizerLift.e x₀) r`, an
equality of subgroups of `Z(K)` (KP Lemma 8.5.19 for the Levi `Z_K`). On the left `Zf` enters
through `C → G_K`, on the right through its factor `C → Z_K`. Since `ι ∘ j = j_K ∘ rationalExtend F K Z` (`rationalExtend_map`), the
two preimages in `Z(F)` agree. The Levi intersection holds for the standard groups by
`MaximalUnramified.localMoyPrasadGroupProperties` and for the minimal congruent groups by
`minimalCongruentMoyPrasad_leviIntersection` (module `KPMinimalCongruentMoyPrasadLevi`).

**`Z(F)_r` from a lift of `G`.** By `comap_centralizer_minimalCongruentMoyPrasad`, the left side
is `P.minimalCongruentCentralizerPointsOfLift (centralizerLift LG) r`. This equals `Z(F)_r` by
`minimalCongruentCentralizerIndependence` (module
`KPMinimalCongruentCentralizerIndependenceProof`), applied to the special torus
`t.toCentralizer` and the lift `centralizerLift LG`.
