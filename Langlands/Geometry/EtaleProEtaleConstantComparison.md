# Constant coefficients: from étale `Ext` to the cohomology of `C(-, A)`

The module `Langlands.Geometry.EtaleProEtaleConstantComparison` specializes
`Langlands.Geometry.EtaleProEtaleCohomologyComparison` to constant coefficients.
For an `R`-module `M`, an additive identification `ε : M ≃+ A` with a discrete
topological abelian group `A`, and a scheme `Y`, it identifies the pro-étale
sheaf attached to the constant étale sheaf `M_Y` with the pro-étale sheaf
`C(-, A)` of continuous maps (weil-conjectures' `continuousSheaf Y A`). It then
deduces an identification
`Extᵠ(R_Y, M_Y) ⟶ Hᵠ(Y_proét, C(-, A))`, bijective for quasi-compact
quasi-separated `Y` and compatible with pullback along isomorphisms of schemes.
The module is internal and asserts no result from the literature. The sheaf
`C(-, A)` is the pro-étale sheaf of continuous maps to a topological group of
Bhatt–Scholze, *The pro-étale topology for schemes*, §4.2.12, as cited by
weil-conjectures' `AlgebraicGeometry/ProEtale/ContinuousSheaf.lean`. For
discrete `A` it is the constant sheaf.

Notation: `R : Type u` is a commutative ring, `Y`, `Y'` are schemes in universe
`u`, `R_Y = unitSheaf Y R` and `M_Y` the Library's constant étale sheaves of
`R`-modules (`constantSheaf Y.smallEtaleTopology (ModuleCat R)`), and
`P = proEtaleFunctor R Y` the exact functor of
`Langlands.Geometry.EtaleProEtaleCohomologyComparison`: lift of the
coefficients to `LiftRing R = ULift R` (`coefficientLift`), forgetting the
module structure, and weil-conjectures' `ν^* = comparisonUpperStar` from abelian
étale to abelian pro-étale sheaves. `c` and `cᵖ` are the constant étale and
pro-étale sheaf functors, and `ℤᵖ_Y = cᵖ(ULift ℤ)`. `proEtaleUnit R Y : ℤᵖ_Y ⟶
P(R_Y)` is the class of the section `1`. All declarations are in the namespace
`Langlands.Geometry.EtaleProEtaleConstantComparison`.

## Generic facts on constant sheaves

- `constantSheafAdj_unit_app_toSheafify`: the unit of Mathlib's constant-sheaf
  adjunction `constantSheafAdj J D hT` at `X` is the value at the terminal
  object `T` of the sheafification map of the constant presheaf `X`. Proof:
  unfold the adjunction.
- `constantCommuteCompose_unit`: for a functor `U : D ⥤ B` commuting with
  sheafification, Mathlib's `constantCommuteCompose J U : c ∘ U ≅ U ∘ c` sends
  the section `U(η_X)` at `T` to the section `η_{U X}`. Proof: Mathlib's
  `sheafComposeIso_inv_fac` and `toSheafify_naturality`, evaluated at `T`.
- `constantHomEquiv_map_uliftZMultiples`: the constant morphism `ℤ ⟶ G`,
  `1 ↦ x`, has the constant section `x` as global section.
- `uliftZMultiplesAddEquiv_comp`: the value at `1` of a morphism out of
  `ULift ℤ` is natural (`rfl`).
- `constantSheaf_hom_ext`: two morphisms out of a constant sheaf of abelian
  groups `c(G)` are equal once they agree after every constant morphism
  `c(ℤ ⟶ G, 1 ↦ x)`. Proof: both are determined by their adjoint maps
  `G ⟶ F(T)`, which agree on each `x`.

## The pro-étale sheaf of a constant sheaf

- `forget₂PreservesSheafification` (instance): the forgetful functor from
  `LiftRing R`-modules to abelian groups preserves sheafification on the small
  étale site, by Mathlib's `Sheaf.preservesSheafification_of_adjunction` for
  the adjunction `ModuleCat.forget₂CoinduceAdj` (forgetful functor left adjoint
  to coinduction).
- `constantSheafCompProEtaleFunctorIso R Y : c ⋙ P ≅ (lift ⋙ forget) ⋙ cᵖ`:
  `P` sends constant sheaves to constant sheaves. Built from Mathlib's
  `constantCommuteCompose` for the lift and for the forgetful functor, and
  weil-conjectures' `comparisonUpperStarConstantSheafIsoAddCommGrpCat Y :
  ν^* ∘ c ≅ cᵖ`. Its component is `constantSheafCompProEtaleFunctorIso_hom_app`.
- `intToLift R : ULift ℤ ⟶ ULift R`, `1 ↦ 1`.
- `etaleUnit_comp_constantCommuteCompose`: the étale class of `1`
  (`etaleUnit R Y` of `Langlands.Geometry.EtaleConstantUnitPullback`), read
  through the two `constantCommuteCompose` isomorphisms, is `c(intToLift R)`.
  Proof: compare global sections (`Sheaf.constantHomEquiv`) using
  `constantHomEquiv_etaleUnit` and `constantCommuteCompose_unit` twice.
- `proEtaleUnit_comp_constantSheafCompProEtaleFunctorIso`: likewise
  `proEtaleUnit R Y` followed by `constantSheafCompProEtaleFunctorIso` at `R` is
  `cᵖ(intToLift R)`. Proof: apply `ν^*` to the previous statement and use the
  naturality of `comparisonUpperStarConstantSheafIsoAddCommGrpCat`.

From here on `M : ModuleCat R` and `ε : M ≃+ A`.

- `liftForgetIso M ε : forget(lift M) ≅ ULift A`, induced by `ε`.
- `constantPoint Y M m : R_Y ⟶ M_Y`, the constant morphism attached to
  `R → M`, `r ↦ r • m`.
- `intMultiples A a : ULift ℤ ⟶ ULift A`, `1 ↦ a`.
- `proEtaleConstantIso Y M ε : P(M_Y) ≅ cᵖ(ULift A)`: the component of
  `constantSheafCompProEtaleFunctorIso` at `M`, then `cᵖ(liftForgetIso M ε)`.
- `proEtaleUnit_comp_proEtaleConstantIso`: `proEtaleUnit R Y ≫
  P(constantPoint Y M m) ≫ proEtaleConstantIso = cᵖ(intMultiples A (ε m))`.
  Proof: naturality of `constantSheafCompProEtaleFunctorIso` moves
  `constantPoint` to the constant side; then
  `proEtaleUnit_comp_constantSheafCompProEtaleFunctorIso`, and the composite
  `ULift ℤ ⟶ ULift A` sends `1` to `ε (1 • m) = ε m`.
- `constantSheafMap_comp_proEtaleConstantIso_inv`: the same identity read
  through the inverse of `proEtaleConstantIso`.

## Continuous maps

From here on `A` carries a discrete topology making it a topological group.

- `intMultiplesCont A a : ℤ → A`, `n ↦ n • a`, as a continuous homomorphism.
- `constantSheafMap_intMultiples_comp`: weil-conjectures'
  `constantSheafIsoContinuousSheaf Y A : cᵖ(ULift A) ≅ C(-, A)` is natural for
  `intMultiples A a`, which corresponds to `continuousSheafMap Y
  (intMultiplesCont A a)` on `C(-, ℤ) ⟶ C(-, A)`. Proof: both sides are
  determined after sheafification of the constant presheaf
  (`sheafify_hom_ext`), where weil-conjectures'
  `toSheafify_constantSheafToContinuousSheaf` reduces them to the same map of
  presheaves.
- `constantIntIsoLowerStar_comp_intMultiples`: for `e : Y' ≅ Y`, the
  constant morphisms `ℤᵖ ⟶ C(-, A)` of a section `a` commute with
  weil-conjectures' identifications `constantIntIsoLowerStar e : ℤᵖ_{Y'} ≅
  (e⁻¹)_* ℤᵖ_Y` and `continuousSheafIsoLowerStar e A : C(-, A) ≅
  (e⁻¹)_* C(-, A)`. Proof: `constantSheafMap_intMultiples_comp` on `Y` and
  `Y'`, then the naturality of `continuousSheafMap`, which holds by
  definition.
- `proEtaleContinuousIso Y M ε : P(M_Y) ≅ C(-, A)`: `proEtaleConstantIso`
  followed by `constantSheafIsoContinuousSheaf`.
- `proEtaleFunctorLowerStar_comp_proEtaleContinuousIso`: let `e : Y' ≅ Y` and
  `ψ : e^* M_Y ⟶ M_{Y'}` be a morphism of étale sheaves with
  `α ≫ e^*(constantPoint Y M m) ≫ ψ = constantPoint Y' M m` for every `m`,
  where `α = unitPullback e.hom R : R_{Y'} ⟶ e^* R_Y` is the pullback of the
  section `1` (`Langlands.Geometry.EtaleCohomologyExt`). Then
  `proEtaleFunctorLowerStar R Y e` (the comparison `(e⁻¹)_* ∘ P ⟶ P ∘ e^*`)
  at `M_Y`, followed by `P(ψ)` and `proEtaleContinuousIso` on `Y'`, equals
  `(e⁻¹)_*` of `proEtaleContinuousIso` on `Y` followed by the inverse of
  `continuousSheafIsoLowerStar e A`. Proof: precompose with the isomorphism
  `C(-, A) ≅ (e⁻¹)_* P(M_Y)` and test on the constant morphisms
  `cᵖ(intMultiples A (ε m))` (`constantSheaf_hom_ext`, `ε` being
  surjective). On each, `constantIntIsoLowerStar_comp_intMultiples` and
  `constantSheafMap_comp_proEtaleConstantIso_inv` rewrite the right side
  through `proEtaleUnit R Y` and `P(constantPoint Y M m)`. Then three rewrites
  carry it to the left side: the naturality of `proEtaleFunctorLowerStar`,
  `proEtaleUnit_pullback` of `Langlands.Geometry.EtaleProEtaleCohomologyComparison`,
  and the hypothesis on `ψ`. `proEtaleUnit_comp_proEtaleConstantIso` on `Y'`
  closes the computation.

## `Ext` classes and the cohomology of `C(-, A)`

`Sheaf.H F q` is Mathlib's sheaf cohomology `Extᵠ(ℤᵖ, F)`.

- `extToContinuousH Y M ε q : Extᵠ(R_Y, M_Y) →+ Hᵠ(Y_proét, C(-, A))`:
  `extToProEtaleH R Y (M_Y) q` (`x ↦ proEtaleUnit ∘ P(x)`) followed by
  `Sheaf.H.map` of `proEtaleContinuousIso`. `extToContinuousH_apply` states this
  as a composition of `Ext` classes (`rfl`).
- `bijective_extToContinuousH`: `extToContinuousH Y M ε q` is bijective when
  `Y` is quasi-compact and quasi-separated. Proof: `bijective_extToProEtaleH`
  of `Langlands.Geometry.EtaleProEtaleCohomologyComparison`, and `Sheaf.H.map`
  of an isomorphism is bijective.
- `extToContinuousH_pullback`: for `e : Y' ≅ Y` and `ψ` as in
  `proEtaleFunctorLowerStar_comp_proEtaleContinuousIso`, and
  `x ∈ Extᵠ(R_Y, M_Y)`,
  `extToContinuousH Y' M ε q ((α ∘ e^*(x)) ∘ ψ) =
  continuousSheafHPullback e A q (extToContinuousH Y M ε q x)`, where
  `continuousSheafHPullback` is weil-conjectures' pullback of the cohomology
  of `C(-, A)` along an isomorphism. Under the identification of the Library's
  étale cohomology with `Ext` (`cohomologyExtIso_cohomologyPullback` of
  `Langlands.Geometry.EtaleCohomologyExt`), `x ↦ α ∘ e^*(x)` is the Library's
  cohomology pullback. Proof: `extToProEtaleH` is compatible with
  postcomposition by `ψ`; then `extToProEtaleH_pullback`, the description
  `continuousSheafHPullback_apply`, and
  `proEtaleFunctorLowerStar_comp_proEtaleContinuousIso`, after normalizing the
  compositions of `Ext` classes of degree `0`.
