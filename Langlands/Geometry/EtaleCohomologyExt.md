# Étale cohomology as `Ext` from the constant sheaf, and pullback

The module `Langlands.Geometry.EtaleCohomologyExt` identifies the Library's
étale cohomology with `Ext` groups from the constant sheaf, compatibly with
pullback along an arbitrary morphism of schemes. It is internal and asserts no
result from the literature: the identification `Hᵠ(Y, F) = Extᵠ(R_Y, F)` is the
standard description of sheaf cohomology as derived functors of
`Hom(R_Y, -) = Γ(Y, -)`.

Notation: `Y`, `Z` are schemes in universe `u`, `R : Type u` a commutative ring,
`ModuleSheaf Y R` the sheaves of `R`-modules on the small étale site of `Y`,
`R_Y = unitSheaf Y R` the constant sheaf (module
`Langlands.Cohomology.EtaleSmoothProperInertia.PullbackExt`), `Γ = sections Y R`
global sections, `cohomology Y R q = Rᵠ Γ` and `g^* = inverseImage g R`.
Morphisms of `ModuleSheaf Y R` lie in universe `u + 1`, and `Ext` is taken with
`HasExt.{u + 1}`. All declarations are in the namespace
`Langlands.Geometry.EtaleCohomologyExt`.

## Generic results

- `fromSingleMk_congr`: Mathlib's cocycle `Cocycle.fromSingleMk f h q' hq' hf`
  from a single complex depends only on `f` (and `h`), not on the presentation of
  the next degree `q'`.
- `mk₀_comp_mapExactFunctor_extMk`: let `L : C ⥤ D` be an exact functor of
  abelian categories, `J` an injective resolution of `B`, `I'` one of `L B`,
  `lam : L(J^•) ⟶ I'^•` a cochain map compatible with the augmentations
  (`mapResolutionAugmentation L J.ι ≫ lam = I'.ι`), `s : A ⟶ J^q` a cocycle and
  `α : A' ⟶ L A`. Then `α ∘ L(J.extMk s) = I'.extMk (α ≫ L(s) ≫ lam^q)` in
  `Extᵠ(A', L B)`. Proof: weil-conjectures'
  `InjectiveResolution.ext_mapExactFunctor_cocycle` is the same statement for
  `ℤ`-indexed resolutions and a cochain map `φ` with a homotopy. Take for `φ` the
  extension by zero of `lam` (through the Library's
  `Langlands.Cohomology.DerivedPlus.mapExtendIso`). The homotopy is an equality,
  checked in degree `0` with `HomologicalComplex.from_single_hom_ext` and the
  compatibility of `lam` with the augmentations. Mathlib's `extMk` is defined
  through the same cocycles, up to `fromSingleMk_congr`.
- `homologyπ_comp_mapHomologyIso_hom`: for a functor `G` preserving homology and
  a short complex `S`,
  `(S.map G).homologyπ ≫ (S.mapHomologyIso G).hom = (S.mapCyclesIso G).hom ≫ G.map S.homologyπ`.
  Proof: compute both sides with a left homology data of `S` and its image under
  `G` (`LeftHomologyData.mapHomologyIso_eq`, `LeftHomologyData.mapCyclesIso_eq`).

## Constant sheaves and sections

- `sectionsAdj Y R`: the constant-sheaf adjunction `constantSheafΓAdj`, written
  with the Library's `sections Y R` as right adjoint.
- `unitPullback g R : R_Z ⟶ g^* R_Y`: the morphism that corresponds under the
  adjunction to the pullback (`sectionsPullback g R`, module
  `Langlands.Geometry.EtaleDerivedGlobalNormalization`) of the section `1` of
  `R_Y`.
- `homEquiv_unitPullback_comp`: for `s : R_Y ⟶ M`, the map `R ⟶ Γ(Z, g^* M)`
  attached to `unitPullback g R ≫ g^*(s)` is the map attached to `s` followed by
  `sectionsPullback g R`. Proof: naturality of the adjunction and of
  `sectionsPullback`.
- `sectionsAb Y R`: global sections followed by forgetting the module structure
  and lifting to `AddCommGrpCat.{u + 1}`; `toAb R` is the last two steps.
- `unitHomAddEquiv`, `unitHomIso`: `Hom(R_Y, M) ≃+ ULift Γ(Y, M)`,
  `s ↦ (adjunct of s)(1)`, natural in `M`, as an isomorphism
  `preadditiveCoyoneda.obj (op R_Y) ≅ sectionsAb Y R`.

## The comparison

- `extComparison R Y`: a family of isomorphisms
  `(sectionsAb Y R).rightDerived n ≅ Extⁿ(R_Y, -)` normalized on cocycles of every
  injective resolution, chosen by weil-conjectures'
  `InjectiveResolution.exists_ext_rightDerived_cocycle_comparison` for
  `unitHomIso`.
- `cohomologyExtIso F q`: the isomorphism of abelian groups
  `ULift Hᵠ(Y_ét, F) ≅ Extᵠ(R_Y, F)`. It is the composite of the identification
  of `Hᵠ(Y_ét, F)` with the homology of `Γ(Y, J^•)` for Mathlib's chosen
  injective resolution `J` of `F`, the comparison of homology with `toAb R`
  (`ShortComplex.mapHomologyIso`), the identification of the homology of
  `sectionsAb Y R` applied to `J^•` with its right derived functor, and
  `extComparison`.
- `cohomologyExtIso_hom_homologyπ`: if a cycle `c` of `Γ(Y, J^•)` in degree `q`
  is the section attached to a cocycle `s : R_Y ⟶ J^q`, then `cohomologyExtIso`
  sends the class of `c` to `J.extMk s`. Proof: transport `c` through
  `mapCyclesIso` and use `homologyπ_comp_mapHomologyIso_hom` and the
  normalization of `extComparison`.
- `exists_cocycle_of_cycle`: every cycle of `Γ(Y, J^•)` is attached to a cocycle
  `s : R_Y ⟶ J^q`.
- `cohomologyExtIso_naturality ψ q`: for a morphism `ψ : F ⟶ G` of sheaves of
  `R`-modules, `cohomologyExtIso` turns the map `Hᵠ(Y_ét, F) ⟶ Hᵠ(Y_ét, G)`
  induced by `ψ` into composition with `ψ` on `Extᵠ(R_Y, -)`. Proof: lift `ψ` to
  a morphism `φ` of Mathlib's injective resolutions (`InjectiveResolution.desc`)
  and compose the naturality squares of each factor of `cohomologyExtIso`: of
  `isoRightDerivedObj` for `sections Y R` and for `sectionsAb Y R`, of
  `ShortComplex.mapHomologyIso` at the morphism of short complexes induced by
  `Γ(φ)`, and of `extComparison`.

## Main result

`cohomologyExtIso_cohomologyPullback`: for every morphism `g : Z ⟶ Y`, sheaf `F`
of `R`-modules on `Y_ét`, degree `q` and `y ∈ Hᵠ(Y_ét, F)`,

```text
cohomologyExtIso (g^* F) q (cohomologyPullback g R q y) =
  unitPullback g R ∘ g^*(cohomologyExtIso F q y)      in Extᵠ(R_Z, g^* F).
```

Proof. Let `J`, `I'` be Mathlib's injective resolutions of `F` and `g^* F`, and
`lam : g^*(J^•) ⟶ I'^•` the lift of the augmentation (the Library's
`AcyclicResolution.lift`; `g^*` is exact, so `g^*(J^•)` is a resolution). Write
`y` as the class of a cycle `c` of `Γ(Y, J^•)` attached to a cocycle `s`. The
right-hand side is `I'.extMk (unitPullback g R ≫ g^*(s) ≫ lam^q)` by
`cohomologyExtIso_hom_homologyπ` and `mk₀_comp_mapExactFunctor_extMk`. By the
Library's `cohomologyPullback_resolutionLift` (module
`Langlands.Geometry.EtaleDerivedResolutionLift`), the cohomology pullback of
`y` is the class of the cycle `c₂ = Γ(lam)(sectionsPullback(c))` of
`Γ(Z, I'^•)`. By `homEquiv_unitPullback_comp`, `c₂` is the section attached to
`unitPullback g R ≫ g^*(s) ≫ lam^q`. So `cohomologyExtIso_hom_homologyπ` for
`g^* F` gives the same class for the left-hand side.
