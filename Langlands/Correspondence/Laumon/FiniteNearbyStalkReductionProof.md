# Finite nearby stalks with a continuous action from the finiteness of nearby cycles

The module `Langlands.Correspondence.Laumon.FiniteNearbyStalkReductionProof` proves
`FiniteNearbyStalkActionReductionStatement` ([statement](FiniteNearbyStalkReductionStatement.md))
as `Langlands.Henniart.Laumon.finiteNearbyStalkActionReduction`. The statement says that
`StrictChartNearbyConstructibleStatement` implies `FiniteNearbyStalkActionStatement`. The premise
says that the nearby cycles of strict charts preserve bounded constructible complexes with
finite coefficients. The conclusion is that, for a finite field `k`, a chart
`f : X ⟶ Spec (endRing k)` locally of finite type and quasi-compact, a finite discrete ring `T`
with `ringChar k` invertible, a bounded constructible `B`, a rational point `x₀` of the special
fibre and `n : ℤ`, the stalk cohomology `nearbyStalkCohomology` of `Ψ(B)` at the lift of `x₀` is
finite. Moreover each orbit map of the action of `Gal(Ω_s/K)` on it is locally constant
(`IsDiscreteContinuousAction`).

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

Actions with open kernel:

- `endMonoidHomOfLaws ρ h1 hmul`: a family `ρ σ : M ⟶ M` of endomorphisms of a module with
  `ρ 1 = 𝟙` and `ρ (σ * τ) = ρ τ ≫ ρ σ`, as a monoid homomorphism `G →* Module.End R M`.
  `toHomUnits_endMonoidHomOfLaws_eq_one_iff`: `σ` maps to `1` in the units exactly when
  `ρ σ = 𝟙`.
- `isDiscreteContinuousAction_of_isOpen`: for such a family on a topological group, if
  `{σ | ρ σ = 𝟙}` is open then every orbit map is locally constant.
- `isDiscreteContinuousAction_of_forall_fixing_finset`: for such a family of
  `Gal(endGenericClosure k/endField k)` on a finite module, with `k` finite, if the elements of
  the inertia group fixing a finite set `S` act trivially, every orbit map is locally constant.

The stalk cohomology:

- `homology_rationalNearbyStalkAction_one`, `homology_rationalNearbyStalkAction_mul`: the maps
  induced on `Hⁿ` by `rationalNearbyStalkAction` satisfy the unit and composition laws of a
  left action.
- `nearbyStalkCohomology_eq_pointSectionsCohomology`: `nearbyStalkCohomology` is
  `pointSectionsCohomology` (module `Langlands.Correspondence.Laumon.FiniteStalkSections`) of the
  stalk `arithmeticNearbyStalk`, by definition.
- `finite_nearbyStalkCohomology`: if the nearby cycles of the chart preserve bounded constructible
  complexes with coefficients `T`, the stalk cohomology of a bounded constructible `B` at the
  lift of a rational point is finite.

Finiteness properties of strict charts (`ι : A →+* endStrictRing k`, `f : X ⟶ Spec A`):

- `quasiCompact_strictTraitGenericPoint`, `quasiSeparated_strictTraitGenericPoint`: the generic
  point `Spec K^nr ⟶ Spec R^nr` is quasi-compact and quasi-separated.
- `quasiCompact_strictChartModel_j`, `quasiSeparated_strictChartModel_j`: so is the inclusion of
  the generic fibre of the strict chart.
- `quasiCompact_strictChartStructure`, `locallyOfFiniteType_strictChartStructure`: the structure
  map of the strict chart is quasi-compact, resp. locally of finite type, when `f` is.
- `compactSpace_strictChartSpecial`: the special fibre is quasi-compact when the structure map is.
- `isNoetherianRing_strictResidueRing`: `R^nr/(t)` is noetherian.
- `quasiSeparatedSpace_strictChartSpecial`: the special fibre is quasi-separated when the
  structure map is locally of finite type.

The reduction:

- `finiteNearbyStalkActionReduction : FiniteNearbyStalkActionReductionStatement`.

## Proofs

**Actions with open kernel.** If `{σ | ρ σ = 𝟙}` is open, it is a neighbourhood of `1`, and its
translate by `σ₀` is a neighbourhood of `σ₀`. For `g` in the translate, `ρ (σ₀⁻¹ g) = 𝟙`, so the
composition law gives `ρ g = ρ σ₀`. Hence `{g | ρ g v = w}` contains a neighbourhood of each of
its points. For a finite module the units of `Module.End R M` form a finite group. The kernel of
`endMonoidHomOfLaws` followed by `MonoidHom.toHomUnits` is `{σ | ρ σ = 𝟙}`. It is open by
`isOpen_ker_of_forall_fixing_finset` (module `Langlands.Correspondence.Laumon.EndConstantsGalois`).

**Laws.** The unit and composition laws on the stalk complex are
`rationalNearbyStalkGalois` (module `Langlands.Correspondence.Laumon.NearbyCyclesRationalGaloisProof`),
and `Hⁿ` is a functor.

**Finiteness.** The pullback of `B` to the strict chart is bounded constructible
(`boundedConstructible_leftDerivedUpperStar_obj_of_scheme` of weil-conjectures). So is its nearby
cycles complex by hypothesis, and so is the pullback of that complex to the point `x`, by the same
theorem. `finite_pointSectionsCohomology_of_boundedConstructible` applies on the separably closed
field `R^nr/(t)` (`isField_strictResidueRing`, `isSepClosed_strictResidueRing` of the module
`Langlands.Correspondence.Laumon.NearbyStalkInertia`).

**Strict charts.** `Spec K^nr ⟶ Spec R^nr` is quasi-compact since its source is quasi-compact and
its target quasi-separated (`quasiCompact_of_compactSpace`), and quasi-separated since its source
is affine (`QuasiSeparated.of_quasiSeparatedSpace`). The other morphisms are base changes, and
quasi-compactness, quasi-separatedness and local finite type are stable under base change
(`quasiCompact_isStableUnderBaseChange`, `quasiSeparated_isStableUnderBaseChange`,
`locallyOfFiniteType_isStableUnderBaseChange`). The special fibre is quasi-compact over the
quasi-compact `Spec (R^nr/(t))` (`QuasiCompact.compactSpace_of_compactSpace`). It is locally of
finite type over the noetherian `Spec (R^nr/(t))`, hence locally noetherian
(`LocallyOfFiniteType.isLocallyNoetherian`), hence quasi-separated
(`IsLocallyNoetherian.quasiSeparatedSpace`).

**The reduction.** Given the premise, specialize it to `A = endRing k` and
`ι = endStrictRingHom k`. The strict-chart lemmas supply the finiteness hypotheses of
`exists_finset_forall_homology_rationalNearbyStalkAction_eq_id` (module
`Langlands.Correspondence.Laumon.NearbyStalkInertia`). Finiteness is
`finite_nearbyStalkCohomology`. That theorem gives a finite set `S` such that the inertia elements
fixing `S` act trivially on the stalk cohomology, and
`isDiscreteContinuousAction_of_forall_fixing_finset` concludes with the two laws above.

Behind these steps lies the classical argument. For each degree `n` there is a finite Galois
subextension `L'` of `Ω_s/K^nr` such that the subgroup `Gal(Ω_s/L')` of elements fixing `L'` acts
trivially on the finitely generated cohomology sheaf `Hⁿ` of the nearby cycles. The finite
quotient `Gal(L'/K^nr)` may act nontrivially. The subgroup of the inertia group fixing the finite
set `S` maps into `Gal(Ω_s/L')`, so it is an open subgroup of inertia acting trivially. The
absolute Galois group of the finite residue field is procyclic. A representation with finite
image on which an open subgroup of inertia acts trivially is therefore continuous.
