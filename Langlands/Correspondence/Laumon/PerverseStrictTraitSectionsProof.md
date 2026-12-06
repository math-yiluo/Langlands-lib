# Sections of `𝓗⁻¹` of a perverse complex over the strict trait at a finite point: proof

Module `Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsProof`, namespace
`Langlands.Henniart.Laumon`. The theorem `perverseStrictTraitSectionsInjective` proves
`PerverseStrictTraitSectionsInjectiveStatement` (module
`Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsStatement`) at its universe parameter.

## The statement

Let `k` be a finite field, `ℓ ≠ char k` a prime, `κ` a finite extension of `k`, `a ∈ κ`, and `F`
an object of `Dᵇc((fourierLine k).left)⟦Λ[ℓ]⟧` on the affine line `A = A¹_k` whose Weil
realization is curve-perverse (`WeilComplex.IsCurvePerverse`). Let `G = 𝓗⁻¹F` be its cohomology
module object in degree `−1`, let

    π = Spec.map (endStrictRingHom κ) ≫ finiteFourierTargetTrait k κ a : S ⟶ A

be the structure map of the strict henselization `S = Spec (endStrictRing κ)` (also written
`endStrictTrait κ`) at the closed point `x` of `A` under `a`, and let
`g = fourierStrictGenericPoint κ : η̄ = Spec (endGenericClosure κ) ⟶ S` be the geometric generic
point. The statement asks that the coefficient sections over `S` of the unit
`π^* G ⟶ g_* g^* π^* G` of `g^* ⊣ g_*` be injective, i.e. that restricting sections of `π^* G`
from `S` to `η̄` is injective.

## Mathematical source

The geometric input is the absence of punctually supported sections of `𝓗⁻¹` of a perverse
sheaf on a curve: A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Astérisque 100
(1982), §4.0, (4.0.1)–(4.0.2), printed pp. 101–102. In the Library this is the third component
of `WeilComplex.IsCurvePerverse` (every subsheaf of finite support of `𝓗⁻¹` vanishes), and the
unit `H ⟶ j_* j^* H` of a Weil sheaf without punctual subsheaves is a monomorphism by
`mono_upperStarLowerStarAdjunction_unit_app` (module
`Langlands.Correspondence.Laumon.PunctualFreeDirectImage`). G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65
(1987), uses the resulting injectivity of `𝓗⁻¹(F)_x̄ → 𝓗⁻¹(F)_η̄` in (2.2.1) and in (2.3.2),
printed pp. 155 and 159–160. The route below is the standard one: the unit is a monomorphism on
the complement of `x`, this survives pullback to the strict trait, and on the strict trait the
complement of the closed point is the generic point.

## The proof

Coefficient sections are morphisms out of the unit object (`condensedRingCoefficientSections`),
so they take monomorphisms to injective maps (`injective_coefficientSections_map_of_mono`). It
suffices that the unit `π^* G ⟶ g_* g^* π^* G` is a monomorphism.

1. **The complement of `x`** (`mono_unit_homologySheaf_of_isCurvePerverse`). Let
   `j = (strictTraitComplement k a).ι : U ⟶ A` be the open complement of `x`; it misses only the
   closed point `x` (`finite_finitePoints_notMem_range_strictTraitComplement`) and is
   quasi-compact. The unit `G ⟶ j_* j^* G` of module objects is a monomorphism. Proof: the unit
   of Weil sheaves at `𝓗⁻¹` of the Weil realization is a monomorphism by
   `mono_upperStarLowerStarAdjunction_unit_app`, so its underlying unit of `ℓ`-adic sheaves on
   the geometric fibre is one (`mono_adicUnit_of_mono_weilUnit`). The kernel `K` of the unit of
   module objects is killed by `j^*` (`isZero_map_kernel_unit_app`: `j^*` of the unit is split
   by the triangle identity). Its pullback to the geometric fibre embeds, as an `ℓ`-adic sheaf,
   into the underlying sheaf of `𝓗⁻¹` of the Weil realization
   (`exists_mono_inverse_upperStar_homologySheaf`, through
   `weilRealizationHomologySheafCarrierIso`). The pullback of that subsheaf along the geometric
   fibre of `j` vanishes (`isZero_upperStar_upperStar_of_comp_eq`,
   `isZero_adicUpperStar_inverse_of_isZero`), so it vanishes (`isZero_of_mono_adicUnit`).
   Vanishing on the geometric fibre detects vanishing (`isZero_adicUpperStar_geometricFiberProj_iff`,
   `isZero_of_isZero_adicSheafEquivCondensedMod_inverse`), so `K = 0`
   (`mono_unit_of_mono_adicUnit`).
2. **Base change to the strict trait** (`mono_unit_strictTraitPreimage`). The map `π` is weakly
   étale (`weaklyEtale_fourierStrictTargetMap_finiteFourierTargetTrait`): by
   `isPointedFourierStrictTarget_finiteFourierTargetTrait` it is isomorphic over `A` to the strict
   localization `Scheme.strictLocalization` of `A` at the geometric point
   `Spec (endConstants κ) ⟶ A` over `x`, where `endConstants κ` is algebraically closed
   (`isAlgClosed_endConstants`), and the map from a strict localization to its base is weakly
   étale. Let `j' : V ⟶ S` be the preimage of `U`; the square formed by
   `j`, `j'`, `π` and the restriction of `π` is cartesian (`isPullback_morphismRestrict`) and both
   horizontal maps are weakly étale. For weakly étale base change the exchange map
   `π^* j_* ⟶ j'_* π_V^*` is an isomorphism (`isIso_lowerStarBaseChange_of_isPullback`), and a
   monomorphic unit is carried along an invertible exchange map
   (`mono_unit_of_isIso_exchangeRight_app`, from
   `Adjunction.map_unit_comp_exchangeRight_app`). This is `mono_unit_of_isPullback`: the unit
   `π^* G ⟶ j'_* j'^* π^* G` is a monomorphism.
3. **From `V` to the generic point** (`mono_unit_strictGenericPoint`). The scheme `S` has two
   points, its closed point and the image of `η̄` (`eq_closedPoint_or_eq_strictGenericPoint`);
   the closed point maps to `x` (`fourierStrictTargetMap_base_closedPoint`), hence lies outside
   `V` (`closedPoint_notMem_strictTraitPreimage`), while the image of `η̄` maps to the generic
   point of `A`, which lies in `U` (`range_fourierStrictGenericPoint_subset`). So `g` factors as
   `g = h ≫ j'` (`strictGenericLift`, `strictGenericLift_fac`) with `h` quasi-compact and
   surjective (`strictGenericLift_surjective`, from the general lemma
   `surjective_lift_base_of_forall_mem`). Let `K` be the kernel of the unit along `g` at `π^* G`.
   Then `g^* K = 0` (`isZero_map_kernel_unit_app`), hence `j'^* K = 0`, because pullback along
   the quasi-compact surjection `h` detects vanishing of `ℓ`-adic sheaves
   (`isZero_upperStar_of_isZero_upperStar_comp`, by `isZero_of_forall_isZero_adicUpperStar`).
   Since `K` embeds in `π^* G`, where the unit along `j'` is a monomorphism, `K = 0`
   (`isZero_of_mono_unit_app`, `mono_unit_of_mono_unit_of_isZero`,
   `mono_unit_of_comp_eq_of_surjective`).
4. **Sections** (`injective_coefficientSections_strictTrait_unit_app`). The monomorphism of
   step 3 gives injectivity on coefficient sections.

## Lemmas of general form

- `isZero_map_kernel_unit_app`, `isZero_of_mono_unit_app`, `mono_unit_of_mono_unit_of_isZero`:
  for an adjunction `L ⊣ R` of preadditive categories, `L` kills the kernel of the unit when it
  preserves monomorphisms; a subobject of an object at which the unit is a monomorphism vanishes
  when `L` kills it; and the unit of one adjunction is a monomorphism when the left adjoint of a
  second adjunction, whose unit at the same object is a monomorphism, kills its kernel.
- `mono_unit_of_isIso_exchangeRight_app`: a monomorphic unit is transported along an exchange
  morphism invertible at the relevant object.
- `mono_unit_of_isPullback`: weakly étale base change of a monomorphic unit of module objects.
- `mono_unit_of_comp_eq_of_surjective`: transfer of a monomorphic unit from `j'` to `h ≫ j'`
  with `h` quasi-compact and surjective.
- `eq_closedPoint_of_asIdeal_ne_bot`, `asIdeal_spec_map_base_eq_bot`: in a local ring satisfying
  `Ring.DimensionLEOne` (every nonzero prime ideal is maximal), a point corresponding to a nonzero
  prime is the closed point; an injective ring map pulls the zero prime back to the zero prime.

## Lean details

- `mono_unit_app_of_heq` transports a monomorphic unit between a morphism `g : W ⟶ Y` and the same
  morphism `g' : W ⟶ Y'` for definitionally equal targets (here `Spec (.of (endStrictRing κ))` and
  `endStrictTrait κ`). `mono_unit_strictGenericPoint_spec` states step 3 with target
  `Spec (.of (endStrictRing κ))`, and `mono_unit_strictGenericPoint` transports it to
  `endStrictTrait κ`, the target of `fourierStrictGenericPoint κ` used in the statement. A direct
  conversion makes the kernel unfold the adjunction and does not finish.
- `injective_coefficientSections_strictTrait_unit_app` is written exactly as the body of
  `PerverseStrictTraitSectionsInjectiveStatement`, with the sections functor at
  `Spec (.of (endStrictRing κ))` and the adjunction at `endStrictTrait κ`. Its conclusion and
  the unfolded statement then differ only in proofs nested in instance terms: the statement,
  being a definition, refers to its auxiliary theorems `_proof_1`, `_proof_2`, …, while this
  file has the proofs found by instance search. The final step is closed with the Library tactic
  `exact_mod_proofs` (module `Langlands.Tactic.ExactModProofs`), which builds a proof term whose
  kernel check compares only these proofs.
- In `exists_mono_inverse_upperStar_homologySheaf` the local `Over` instance is introduced with
  `letI`; the style linter's preference for `let` is switched off there, because with `let` the
  kernel check of the proof does not finish. `mono_unit_homologySheaf_of_isCurvePerverse` runs
  with `maxHeartbeats 1000000`.
- The definitions `strictTraitClosedPoint`, `strictTraitComplement` and `strictGenericLift` and the
  instances `quasiCompact_strictTraitComplement_ι`, `quasiCompact_strictGenericLift`,
  `weaklyEtale_fourierStrictTargetMap_finiteFourierTargetTrait` and
  `weaklyEtale_specMap_comp_finiteFourierTargetTrait` are introduced here for the proof.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
