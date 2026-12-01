# Nearby and vanishing cycles of the unit on the identity chart: proof

Module `Langlands.Correspondence.Laumon.StrictIdentityTraitCycles`. The theorem
`Langlands.Henniart.Laumon.strictIdentityTraitCycles` proves
`Langlands.Henniart.Laumon.StrictIdentityTraitCyclesStatement` (module
`Langlands.Correspondence.Laumon.VanishingCycles`) at its universe parameter `u`.

## The statement

Notation is that of [nearby cycles on the strict charts](NearbyCycles.md) and
[vanishing cycles](VanishingCycles.md). Let `T` be a finite discrete commutative ring,
`Λ = Profinite.continuousMapRingObj T`, `k` a field with `ringChar k` invertible in `T`, and
consider the identity chart `f = 𝟙 (Spec (endRing k))` with `ι = endStrictRingHom k`. Let
`M = traitNearbyModel ι f` be its model, with total space the strict chart `X^nr`, projection
`p = strictChartProjection ι f : X^nr ⟶ X` and special fibre `i`. For the tensor unit `𝟙` on
`X`, let `sp = nearbySpecialization Λ f 𝟙 : Li^* Lp^* 𝟙 ⟶ Ψ(𝟙)` be specialization and
`Φ(𝟙) = vanishingCycles Λ f 𝟙` the vanishing cycles. The statement has three parts:

1. `sp` is an isomorphism;
2. `Φ(𝟙)` is zero;
3. for every `σ ∈ Gal(endGenericClosure k/endField k)` with
   `(strictRingGalois σ).comp ι = ι`, with `s_σ = strictChartSpecialGalois f σ hσ` the action on
   the special fibre,
   `Ls_σ^*(sp) ≫ nearbyCyclesAction Λ f 𝟙 σ hσ = (Ls_σ^*(S) ≪≫ U_{s_σ} ≪≫ S⁻¹).hom ≫ sp`,
   where `S = specialFibreUnitIso Λ f : Li^* Lp^* 𝟙 ≅ 𝟙` and `U_{s_σ}` is the unit isomorphism
   `leftDerivedUpperStarUnitIso Λ s_σ`.

The source is SGA 7 XIII, (2.1.2.3) and Proposition (2.1.4), pp. 99–100, for the identity map
of a henselian trait, as explained in [vanishing cycles](VanishingCycles.md).

The proof does not use the hypothesis `IsUnit (ringChar k : T)`: parts 1 and 2 hold for every
finite discrete `T` and every field `k`, and part 3 for every commutative condensed ring `Λ`
and every chart. The lemmas below are stated in that generality: parts 1 and 2 for every chart
`f : X ⟶ Spec A` that is an isomorphism, with any `ι : A →+* endStrictRing k`.

## The proof

### The specialization unit of a chart along an isomorphism

`isIso_unit_traitNearbyModel_of_isIso`: for an isomorphism `f : X ⟶ Spec A`, the specialization
unit `M.unit Λ` of `M = traitNearbyModel ι f` is invertible. The model `M.toGeneric` of the
geometric generic fibre of `M` (same total space and inclusions, `ε = 𝟙`) maps to the strict
target trait `strictTargetTrait k = ofTrait (strictGenericHom k) (strictResidue k)` by
weil-conjectures' `NearbyCyclesModel.Hom.toOfTrait`, with:

- on total spaces, the structure map `strictChartStructure ι f : X^nr ⟶ Spec R^nr`;
- on geometric generic fibres, the second projection of the pullback defining the geometric
  generic fibre, to `Spec Ω_s`;
- on special fibres, the second projection of the pullback defining the special fibre.

The two compatibilities are pullback conditions: for the special fibre directly, for the
generic fibre after composing the two pullback squares that define the geometric generic fibre
with the factorization `Spec Ω_s ⟶ Spec K^nr ⟶ Spec R^nr` of `Spec (strictGenericHom k)`. Since
`f` is an isomorphism, its base changes, the structure map of the strict chart and the map of
geometric generic fibres, are isomorphisms. So the pullback exchange of this morphism of models
is invertible (`NearbyCyclesModel.Hom.isIso_pullbackExchange_of_isIso`). The specialization
unit of the strict target trait is invertible (`isIso_unit_strictTargetTrait` of
[the specialization unit of the strict target trait](StrictTargetTraitUnit.md)), and
`NearbyCyclesModel.Hom.isIso_unit_of_isIso_pullbackExchange_app` transfers this to
`M.toGeneric`. Finally `NearbyCyclesModel.isIso_unit_of_isIso_unit_toGeneric` gives the
invertibility of `M.unit Λ`. As in `StrictTargetTraitUnit`, the invertibility of the unit of
the strict target trait is passed with `exact_mod_proofs`, and the morphism of models is taken
from the type of the exchange hypothesis.

### Parts 1 and 2

- `isIso_chartSpecialization_unit_of_isIso`: by `chartSpecialization_unit`
  ([naturality of specialization: proof](NearbySpecializationProof.md)),
  `M.unit Λ = U_i⁻¹ ≫ chartSpecialization Λ f 𝟙` with `U_i = leftDerivedUpperStarUnitIso Λ i`.
  The left side is invertible, so the specialization map at the unit of `X^nr` is.
- `isIso_nearbySpecialization_unit_of_isIso`: `sp = chartSpecialization Λ f (Lp^* 𝟙)`. By
  naturality of specialization (`chartSpecialization_naturality`) at the unit isomorphism
  `U_p : Lp^* 𝟙 ≅ 𝟙`, `sp ≫ Ψ(U_p.hom) = Li^*(U_p.hom) ≫ chartSpecialization Λ f 𝟙`. The right
  side is invertible, and `Ψ(U_p.hom)` is invertible, so `sp` is.
- `isZero_vanishingCycles_unit_of_isIso`: `Φ(𝟙)` is the third object of the chosen
  distinguished triangle on `sp` (`chosenCoconeTriangle_distinguished`), and the third object of
  a distinguished triangle whose first morphism is an isomorphism is zero
  (`Triangle.isZero₃_of_isIso₁`).

### Part 3

By the action clause of `NearbySpecializationNaturalityStatement`, proved as
`nearbySpecialization_nearbyCyclesAction` in
[naturality of specialization: proof](NearbySpecializationProof.md), the left side of part 3 is
`ψ_{Lp^* 𝟙} ≫ Li^*(c) ≫ sp`, where `ψ = pullbackSquareComparison Λ sq` is the comparison
`Li^* ⋙ Ls_σ^* ≅ Lg_σ^* ⋙ Li^*` of the special square `sq` of `traitNearbyModelGalois f σ hσ`,
`g_σ = strictChartGalois f σ hσ` is the action on the strict chart, and `c` is the inverse of
`leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)` at `𝟙`, a map
`Lg_σ^* Lp^* 𝟙 ⟶ Lp^* 𝟙`. The rest is a computation with unit isomorphisms; write `U_q` for
`leftDerivedUpperStarUnitIso Λ q`.

- weil-conjectures' `pullbackSquareComparison_hom_app_unit` gives the comparison at the unit:
  `ψ_𝟙 = Ls_σ^*(U_i.hom) ≫ U_{s_σ}.hom ≫ U_i.inv ≫ Li^*(U_{g_σ}.inv)`.
- `leftDerivedUpperStarCompOfEq_inv_app_unit`: for `p ≫ q = pq`, the inverse of
  `leftDerivedUpperStarCompOfEq Λ h` at the unit is
  `Lp^*(U_q.hom) ≫ U_p.hom ≫ U_pq.inv`. After substituting `pq`, this is the inverse form of
  the weil-conjectures lemma `leftDerivedUpperStarComp_hom_app_unit`. For
  `g_σ ≫ p = p` it gives `c = Lg_σ^*(U_p.hom) ≫ U_{g_σ}.hom ≫ U_p.inv`.
- By definition `S = Li^*(U_p) ≪≫ U_i` (`specialFibreUnitIso`).
- `comp_map_eq_unitIso_aux` is the remaining computation in arbitrary categories. For functors
  `Fi`, `Fs`, `FG`, isomorphisms `Up : P ≅ e`, `Ui : Fi e ≅ e'`, `Us : Fs e' ≅ e'`,
  `UG : FG e ≅ e`, `S = Fi(Up) ≪≫ Ui`, a transformation `ψ : Fi ⋙ Fs ⟶ FG ⋙ Fi` with
  `ψ_e = Fs(Ui.hom) ≫ Us.hom ≫ Ui.inv ≫ Fi(UG.inv)` and
  `c = FG(Up.hom) ≫ UG.hom ≫ Up.inv`, it concludes
  `ψ_P ≫ Fi(c) ≫ n = (Fs(S) ≪≫ Us ≪≫ S⁻¹).hom ≫ n` for every `n`. The proof moves `Up.hom`
  across `ψ` by naturality and cancels the inverse pairs.

The private theorem `nearbySpecialization_nearbyCyclesAction_unit_core` combines these with
`ψ`, `c`, `S` and `U_{s_σ}` as variables under hypotheses `ψ = …`, `c = …`, `S = …`,
`U_{s_σ} = …`, and with `U_p`, `U_i`, `U_{g_σ}` introduced as variables equal to the unit
isomorphisms. `nearbySpecialization_nearbyCyclesAction_unit` states part 3 for every chart and
every commutative condensed ring `Λ`; it is `nearbySpecialization_nearbyCyclesAction` followed
by the core theorem at `_ rfl`. This arrangement concerns the cost of checking only, as for the
theorems with suffix `_core` in `NearbySpecializationProof`: with the concrete comparison and
unit isomorphisms in place, the kernel unfolds the derived functors when it checks the
application of the abstract lemma.

### Assembly

`strictIdentityTraitCycles` introduces `T`, `k` and the unused hypothesis, and gives the three
parts by `isIso_nearbySpecialization_unit_of_isIso`, `isZero_vanishingCycles_unit_of_isIso` and
`nearbySpecialization_nearbyCyclesAction_unit` at `ι = endStrictRingHom k` and
`f = 𝟙 (Spec (endRing k))`.

## Axioms

`#print axioms Langlands.Henniart.Laumon.strictIdentityTraitCycles` lists only `propext`,
`Classical.choice` and `Quot.sound`.

## Imports

The module imports `Langlands.Correspondence.Laumon.VanishingCycles` (the statement),
`Langlands.Correspondence.Laumon.NearbySpecializationProof` (`chartSpecialization_unit`,
`chartSpecialization_naturality`, `nearbySpecialization_nearbyCyclesAction`) and
`Langlands.Correspondence.Laumon.StrictTargetTraitUnit` (`isIso_unit_strictTargetTrait`). Like
the statement's module, it removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`CategoryTheory.sfbRegularAbSymmetric` and makes `HasDerivedCategory.ofIsGrothendieckAbelian` a
local instance. Two proofs carry explicit finite `maxHeartbeats` limits:
`isIso_unit_traitNearbyModel_of_isIso` and `nearbySpecialization_nearbyCyclesAction_unit_core`.
