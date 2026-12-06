# Derived sections at a separably closed point and global sections of cohomology

Module `Langlands.Correspondence.Laumon.SepClosedSectionsHomology`. It contains
auxiliary constructions and lemmas only; it states no result of the literature.
It builds on `SchemeSectionsHom` (the pulled-back shifted unit
`schemeSectionsUnit`), on `SchemeSectionsTransport` (the transport
`schemeSectionsTransport`), on `PointUnitEnd`, and on the pro-étale module-object
API of the `weil-conjectures` package: derived pullbacks `L(f^*)`, the
commutation `leftDerivedUpperStarHomologyIso f n : Hⁿ ⋙ f^* ≅ L(f^*) ⋙ Hⁿ`, the
trivialization `upperStarIsoIdOfIsSepClosed` of the pullback along an
endomorphism of the spectrum of a separably closed field, and the pullback of
global sections `upperStarSectionMap`.

## Setting

`Λ` is the condensed ring `Profinite.padicAlgClRingObj ℓ` of `ℚ̄_ℓ`. Let `F` be a
separably closed field, `x : Spec F ⟶ T` a morphism of schemes, `N` an object of
the derived category of module objects over `condensedRingObj Λ T` on the
pro-étale site of `T`, and `n ∈ ℤ`. Write `π : Spec F ⟶ Spec ℤ` for the structure
morphism, so that `schemeSectionsUnit Λ (Spec F) n = Lπ^*(Λ[-n])`.

## The identification

`sepClosedSectionsHomology ℓ x n N` sends a morphism
`v : Lπ^*(Λ[-n]) ⟶ Lx^* N` to the global section `𝟙 ⟶ x^* Hⁿ(N)` given by

  `homologyPointUnitIso⁻¹ ≫ Hⁿ(v) ≫ (leftDerivedUpperStarHomologyIso x n)⁻¹`,

where `homologyPointUnitIso : Hⁿ(Lπ^*(Λ[-n])) ≅ 𝟙` is the isomorphism of the
module `PointUnitEnd`.

- `bijective_sepClosedSectionsHomology`: the map is bijective. On a separably
  closed point `Hⁿ` is bijective on morphisms out of `Lπ^*(Λ[-n])`
  (`homologyFunctor_map_bijective_pointUnit`), and composition with an
  isomorphism on either side is a bijection (`bijective_comp_left_of_inv`,
  `bijective_comp_right_of_inv`).

## Equivariance

Let `σ` be an endomorphism of `Spec F` with `h : σ ≫ x = x`, and let
`τ = upperStarIsoIdOfIsSepClosed Λ σ : σ^* ≅ 𝟭`.

- `sepClosedSectionsHomology_transport`: the identification carries the
  transport along `σ` (`schemeSectionsTransport Λ σ h n`) to the pullback of
  global sections along `σ` (`upperStarSectionMap Λ σ h (Hⁿ N)`).

The proof runs through the following lemmas.

1. `upperStarIsoIdOfIsSepClosed_inv_app_upperStar_unit`: for `g : Spec F ⟶ T`
   with `σ ≫ g = g`, the component of `τ⁻¹` at `g^* 𝟙` is
   `(upperStarEqToIso h)⁻¹ ≫ upperStarComp σ g` at `𝟙`. It follows from the
   naturality of `τ⁻¹` along the unit comparison `ε_g : 𝟙 ≅ g^* 𝟙`, from the
   value `τ⁻¹ = ε_σ` at the unit
   (`CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit`), and from
   the compatibility of the unit comparisons with composition
   (`εIso_hom_comp_upperStarEqToIso_hom` below). The chase is
   `app_obj_unit_eq_of_εIso`.
2. `upperStarIsoIdOfIsSepClosed_inv_app_upperStar`: the same holds at `g^* N`
   for every module `N` isomorphic to the unit, by naturality
   (`app_obj_eq_of_iso`).
3. `leftDerivedUpperStarCompOfEq_hom_app_specZUnitShift`: the composition
   isomorphism `Lπ^* ≅ Lπ^* ⋙ Lσ^*` along `σ ≫ π = π`
   (`leftDerivedUpperStarCompOfEq`), at `Λ[-n]`, is the inverse of the
   trivialization `Functor.leftDerivedFunctorIdIso τ : L(σ^*) ≅ 𝟭` at
   `Lπ^*(Λ[-n])`. Since `Hⁿ` is injective on morphisms out of `Lπ^*(Λ[-n])`, it
   suffices to compare the images under `Hⁿ`. These are computed by
   `leftDerivedUpperStarHomologyIso_compOfEq_hom_app` and
   `homologyFunctor_map_leftDerivedFunctorIdIso_inv_app`, and step 2 applies to
   the isomorphism `Hⁿ(Λ[-n]) ≅ 𝟙` given by the shift isomorphism of the homology
   functors and `DerivedCategory.singleFunctorCompHomologyFunctorIso`. The chase
   is `eq_app_comp_of_hom_comp_eq`.
4. `schemeSectionsTransport_eq_comp`: the transport along `σ` is
   postcomposition with `(Functor.leftDerivedFunctorIdIso τ)⁻¹` at `Lx^* N`
   followed by the inverse of the composition isomorphism
   `Lx^* ≅ Lx^* ⋙ Lσ^*` along `h`. This is step 3 combined with the naturality of
   `(Functor.leftDerivedFunctorIdIso τ)⁻¹` (`comp_map_comp_eq_comp_app`).
5. `homologyIso_hom_app_comp_map_galois`: conjugated by
   `leftDerivedUpperStarHomologyIso x n`, `Hⁿ` carries this endomorphism of
   `Lx^* N` to `τ⁻¹ ≫ (upperStarComp σ x)⁻¹ ≫ upperStarEqToIso h` at
   `x^* Hⁿ(N)`. The chase is `hom_comp_eq_of_app_chase`, with
   `homologyFunctor_map_leftDerivedFunctorIdIso_inv_app` and
   `homologyFunctor_map_compOfEq_inv_app`.
6. The theorem follows from steps 4 and 5 (chase
   `comp_inv_eq_comp_of_hom_comp_eq`) and from
   `CondensedRing.comp_inv_app_comp_upperStarComp_inv_app_eq_upperStarSectionMap`
   of `weil-conjectures`, which identifies
   `τ⁻¹ ≫ (upperStarComp σ x)⁻¹ ≫ upperStarEqToIso h` on global sections with
   `upperStarSectionMap`, given the value of `τ⁻¹` at the unit.

## Coherence lemmas

These hold for an arbitrary commutative monoid object `Λ` in condensed abelian
groups and morphisms `f : X ⟶ Y`, `g : Y ⟶ Z` with `h : f ≫ g = fg`.

- `leftDerivedUpperStarHomologyIso_compOfEq_hom_app`: the commutation of derived
  pullback with `Hⁿ` is compatible with the composition isomorphisms
  `L(fg)^* ≅ Lg^* ⋙ Lf^*` and `fg^* ≅ g^* ⋙ f^*` transported along `h`. It is
  `leftDerivedUpperStarHomologyIso_comp_hom_app` of `weil-conjectures` after
  substituting `h`.
- `homologyFunctor_map_compOfEq_inv_app`: the same statement for the inverse of
  the derived composition isomorphism.
- `homologyFunctor_map_leftDerivedFunctorIdIso_inv_app`: for `κ : σ^* ≅ 𝟭`,
  `Hⁿ` of the inverse of `Functor.leftDerivedFunctorIdIso κ` is `κ⁻¹` followed
  by the commutation of `Lσ^*` with `Hⁿ`; from
  `leftDerivedUpperStarHomologyIso_hom_app_idIso` of `weil-conjectures`.
- `εIso_hom_comp_upperStarEqToIso_hom`: the unit comparison of `fg^*` is that of
  `f^*`, then `f^*` of that of `g^*`, then the composition isomorphism
  transported along `h`; from `εIso_hom_comp` of `weil-conjectures`.

## Diagram chases

The section `Chase` proves elementary lemmas in an arbitrary category:
`functor_map_hom_inv_id_app`, `functor_map_inv_hom_id_app`,
`functor_map_map_hom_inv_id` (a functor preserves inverse pairs),
`bijective_comp_right_of_inv` and `bijective_comp_left_of_inv`,
`inv_comp_eq_of_hom_comp_eq` and `inv_eq_of_hom_comp_eq` (solving an equation of
composites for an inverse), and the naturality chases `app_obj_unit_eq_of_εIso`,
`app_obj_eq_of_iso`, `eq_app_comp_of_hom_comp_eq`, `comp_map_comp_eq_comp_app`,
`hom_comp_eq_of_app_chase` and `comp_inv_eq_comp_of_hom_comp_eq`, in which a
natural transformation `τ : 𝟭 ⟶ S` is a variable. They are stated for morphisms
with explicit inverses rather than for isomorphisms, so that their hypotheses
are instantiated by components of natural isomorphisms and their inverse
equations as they stand.

## Kernel checking

In steps 1, 2 and 5 the instantiated chase lemmas meet the same object in
different but definitionally equal presentations, for example
`(Hⁿ ⋙ x^*).obj N` and `x^*.obj (Hⁿ.obj N)`, or module categories over
`condensedRingObj Λ T` whose monoid structure is given by the instance
`ModuleObjectRingedComparison.coefficientMonoid` on one side and by
`Functor.monObjObj` on the other. A plain kernel check of these proofs exceeds
the kernel's limit. The module therefore defines the local elaborator
`exact_pullback_opaque [c₁, …] e`. It closes the goal with `e` through
`applyWithOpaqueExpand` of the module `Langlands.Tactic.OpaqueExpand`. The
kernel checks `e` against the goal in an auxiliary theorem. Its parameters are
the constants selected by `opaqueSelection` from the base list `opaqueBase`
together with `CondensedRing.upperStar` and `DerivedCategory.homologyFunctor`.
The constants `cᵢ` are unfolded first; every use here gives an empty list. In
step 3 only the final conversion is affected, and it is checked by `exact_opaque`
(module `Langlands.Tactic.ExactOpaque`), with the homology functor, `τ`, the
induced trivialization of `L(σ^*)`, the commutation isomorphism and the derived
composition isomorphism as parameters.
