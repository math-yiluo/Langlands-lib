# From `Ext` on the small étale site to pro-étale cohomology

The module `Langlands.Geometry.EtaleProEtaleCohomologyComparison` connects the
Library's étale `Ext` groups out of the constant sheaf `R_Y` (equivalently, by
`Langlands.Geometry.EtaleCohomologyExt`, the Library's étale cohomology) with
weil-conjectures' pro-étale cohomology `Sheaf.H` of abelian pro-étale sheaves.
The map is bijective for quasi-compact quasi-separated schemes and compatible
with pullback along isomorphisms of schemes. The module is internal and asserts
no result from the literature. The bijectivity combines weil-conjectures'
comparison of étale with pro-étale cohomology (`bijective_cohomologyComparison`)
with the description of cohomology as `Ext` out of the constant sheaf.

Notation: `R : Type u` is a commutative ring, `Y`, `Z` are schemes in universe
`u`, `ModuleSheaf Y R` the sheaves of `R`-modules on the small étale site,
`R_Y = unitSheaf Y R`, `F↑` the lift to coefficients `LiftRing R = ULift R`,
`forget = Etale.sheafForget₂`, and `ν^* ⊣ ν_*` weil-conjectures'
`ProEtale.comparisonUpperStar ⊣ ProEtale.comparisonLowerStar` between abelian
étale and pro-étale sheaves (`ProEtale.comparisonAdjunction`). `ℤ` denotes the
constant abelian sheaf with value `ULift ℤ`: `ℤ_Y` on the étale site and
`ℤᵖ_Y` on the pro-étale site. `κ_Y : ℤᵖ_Y ≅ ν^* ℤ_Y` is weil-conjectures'
`ProEtale.constantIntIsoComparisonUpperStar Y`. For `g : Z ⟶ Y`, `g^* ⊣ g_*`
are the pro-étale `ProEtale.upperStar` and `ProEtale.lowerStar`, unless marked
étale. All declarations are in the namespace
`Langlands.Geometry.EtaleProEtaleCohomologyComparison`.

## Generic results on `Ext` and exact functors

For exact functors `F`, `G` of abelian categories, `F.mapExtComp u Y n` is the
map `e ↦ u ∘ F(e)` on `Ext` groups (weil-conjectures).

- `mapExtComp_mapExtComp`: `e ↦ u ∘ F(e)` followed by `e' ↦ w ∘ G(e')` is
  `e ↦ (w ≫ G(u)) ∘ (F ⋙ G)(e)`. Proof: Mathlib's
  `Abelian.Ext.mapExactFunctor_mapExactFunctor` and associativity of the
  composition of `Ext` classes.
- `mapExtComp_comp_mk₀_app`: for a natural transformation `τ : G₁ ⟶ G₂` of
  exact functors, `(u ∘ G₁(e)) ∘ τ_Y = (u ≫ τ_X) ∘ G₂(e)`. Proof: Mathlib's
  `Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp`.

## The pullback of `ℤ` along `ν` and along morphisms of schemes

For `g : Z ⟶ Y` (section `ProEtaleUnit`):

- `comparisonLowerStar_map_lowerStar`: `ν_* ∘ g_* = g_*^{ét} ∘ ν_*` on
  morphisms (definitional: both restrict sections along base change).
- `constantHomEquiv_comparisonAdjunction_unit`: the morphism
  `ℤ_S ⟶ ν_* ℤᵖ_S`, the unit of `ν^* ⊣ ν_*` followed by `ν_*(κ_S⁻¹)`, has the
  section `1` of `ℤᵖ_S` as its value at the terminal object. Proof: `κ_S` is
  `leftAdjointUniq` of the two adjunctions `constantSheaf ⋙ ν^* ⊣ Γ` and
  `constantSheaf ⊣ Γ` (weil-conjectures'
  `ProEtale.comparisonUpperStarConstantSheafIsoAddCommGrpCat`). Apply Mathlib's
  `unit_leftAdjointUniq_hom_app`.
- `constantIntSheaf_map_eq`: two restrictions of a section of `ℤᵖ_Y` over the
  terminal object `Scheme.ProEt.mk (𝟙 Y)` along any two maps agree (the maps
  are equal, the target being terminal). `map_hom_map_inv_apply`: restriction
  along an isomorphism and back is the identity.
- `comparisonUpperStarUpperStarIso_hom` (definitional) and
  `upperStarConstantIntIso_inv_comp_eq` unfold weil-conjectures'
  `ProEtale.comparisonUpperStarUpperStarIso` (`ν^* g^* ≅ g^* ν^*`, the conjugate
  of `ν_* g_* = g_* ν_*`) and `ProEtale.upperStarConstantIntIso g`
  (`ℤᵖ_Z ≅ g^* ℤᵖ_Y`, built from `κ`, `Scheme.upperStarConstantSheafIso` and
  `comparisonUpperStarUpperStarIso`).
- `etale_unit_key`: two morphisms `ℤ_Y ⟶ g_*^{ét} ν_* ℤᵖ_Z` agree. The first is
  the étale unit of `g^* ⊣ g_*` followed by `g_*` of
  `(constantIntUpperStarIso g).inv` and of the map `ℤ_Z ⟶ ν_* ℤᵖ_Z` above. The
  second is the map `ℤ_Y ⟶ ν_* ℤᵖ_Y` above followed by `ν_*` of
  weil-conjectures' `ProEtale.constantIntSheafToLowerStar g : ℤᵖ_Y ⟶ g_* ℤᵖ_Z`
  (the map restricting the section `1`). Proof: compare values at the terminal
  object `Scheme.Etale.mk (𝟙 Y)`. With `constantHomEquiv_eq_map`,
  `constantHomEquiv_id_map` and `constantHomEquiv_unit_constantIntUpperStarIso`
  (module `Langlands.Geometry.EtaleConstantUnitPullback`), and with
  `constantHomEquiv_comparisonAdjunction_unit`, both values are restrictions of
  the section `1` of `ℤᵖ_Z` to `g⁻¹(Y)`; conclude by `constantIntSheaf_map_eq`.
- `unit_app_upperStarConstantIntIso_inv`: the transpose of
  `(upperStarConstantIntIso g).inv : g^* ℤᵖ_Y ⟶ ℤᵖ_Z` under `g^* ⊣ g_*` is
  `constantIntSheafToLowerStar g`. Proof: precompose with `κ_Y⁻¹` and transpose
  under `ν^* ⊣ ν_*`. Mathlib's `unit_conjugateEquiv_symm` for the conjugate
  `comparisonUpperStarUpperStarIso` turns the units of `ν` and of `g` into the
  étale ones. Naturality of the unit of `ν^* ⊣ ν_*` reduces the claim to
  `etale_unit_key`.
- For an isomorphism `e : Z ≅ Y`, where weil-conjectures reads `e^*` as the
  pushforward `(e⁻¹)_*` (`ProEtale.upperStarIsoLowerStarInv`) and identifies
  `ℤᵖ_Z ≅ (e⁻¹)_* ℤᵖ_Y` (`ProEtale.constantIntIsoLowerStar e`):
  - `constantIntSheafToLowerStar_comp_lowerStar_map`:
    `constantIntSheafToLowerStar e.hom` followed by `e_*` of
    `constantIntSheafToLowerStar e.inv` is the unit `ℤᵖ_Y ⟶ e_* (e⁻¹)_* ℤᵖ_Y`
    (`ProEtale.lowerStarUnit`). Proof: compare global sections with
    `ProEtale.constantIntSheafHomAddEquiv`; both are restrictions of `1`
    (components from `ProEtale.lowerStarFactor_inv_app_hom_app` and
    `ProEtale.lowerStarId_inv_app_hom_app`), so `constantIntSheaf_map_eq`
    applies.
  - `upperStarConstantIntIso_inv_eq`: `(upperStarConstantIntIso e.hom).inv` is
    `e^* ℤᵖ_Y ≅ (e⁻¹)_* ℤᵖ_Y` followed by `(constantIntIsoLowerStar e).inv`.
    Proof: transpose under `g^* ⊣ g_*`, use
    `unit_app_upperStarConstantIntIso_inv`, weil-conjectures'
    `ProEtale.upperStarLowerStarAdjunction_unit_app_comp_map_upperStarIsoLowerStarInv`,
    `constantIntSheafToLowerStar_comp_lowerStar_map` and
    `ProEtale.constantIntSheafToLowerStar_eq_constantIntIsoLowerStar_hom`.
  - `constantIntIsoLowerStar_hom_comp_upperStarIsoLowerStarInv_inv`: the
    composite `ℤᵖ_Z ≅ (e⁻¹)_* ℤᵖ_Y ≅ e^* ℤᵖ_Y` is `upperStarConstantIntIso e.hom`
    (from the previous item).
  - **`unit_comparisonUpperStar_pullback`**: the composite
    `ℤᵖ_Z ≅ (e⁻¹)_* ℤᵖ_Y ≅ (e⁻¹)_* ν^* ℤ_Y ≅ e^* ν^* ℤ_Y ≅ ν^* e^* ℤ_Y` equals
    `κ_Z` followed by `ν^*` of `constantIntUpperStarIso e.hom`. Proof:
    naturality of `upperStarIsoLowerStarInv`, the previous item, and the
    unfolding `upperStarConstantIntIso_hom_eq` (definitional).

## The comparison map

`hasExt_moduleSheaf`, `hasExt_sheafEtaleLift`, `hasExt_sheafEtaleAb` and
`hasExt_sheafProEtAb` provide `HasExt.{u + 1}` for the categories involved, as
local instances.

- `proEtaleFunctor R Y = sheafLift ⋙ forget ⋙ ν^*`, the exact functor from
  `ModuleSheaf Y R` to abelian pro-étale sheaves.
- `proEtaleUnit R Y : ℤᵖ_Y ⟶ P(R_Y)` (with `P = proEtaleFunctor R Y`) is `κ_Y`
  followed by `ν^*` of the class of `1`: `Sheaf.constantIntToRing` followed by
  `forget` of `sheafLiftUnitSheafIso`.
- `extToProEtaleH R Y F q : Extᵠ(R_Y, F) →+ Hᵠ(Y_proét, P(F))`,
  `e ↦ proEtaleUnit ∘ P(e)`.
- **`bijective_extToProEtaleH`**: for `Y` quasi-compact and quasi-separated,
  `extToProEtaleH R Y F q` is bijective. Proof: by `mapExtComp_mapExtComp` it
  is the composite of three bijections:
  1. the lift `Extᵠ(R_Y, F) ⟶ Extᵠ(R_Y↑, F↑)` composed with
     `sheafLiftUnitSheafIso`, bijective by Mathlib's
     `mapExt_bijective_of_preservesInjectiveObjects` and the Library's
     `Langlands.CategoryTheory.ExtMapTransfer.bijective_mk₀_comp`;
  2. weil-conjectures' `Etale.bijective_mapExtComp_constantIntToRing`,
     comparing `Ext` over `ULift R` with abelian `Ext` out of `ℤ`;
  3. weil-conjectures' `bijective_cohomologyComparison`, the comparison of
     étale with pro-étale cohomology.

## Pullback along an isomorphism

For `e : Y' ≅ Y`:

- `forgetComparisonLowerStarIso R Y e`: the isomorphism
  `(e⁻¹)_* ∘ ν^* ∘ forget ≅ ν^* ∘ forget ∘ e^*` (étale `e^*` on lifted
  sheaves), composed from `upperStarIsoLowerStarInv`,
  `comparisonUpperStarUpperStarIso` and weil-conjectures'
  `Etale.upperStarForget₂`. `forgetComparisonLowerStarIso_hom_app` gives its
  components.
- `proEtaleFunctorLowerStar R Y e : P_Y ⋙ (e⁻¹)_* ⟶ e^* ⋙ P_{Y'}`, the
  previous isomorphism followed by `ν^*` of the mate `liftUpperStarMate`
  (module `Langlands.Geometry.EtaleConstantUnitPullback`);
  `proEtaleFunctorLowerStar_app` (definitional) gives its components.
- `proEtaleUnit_pullback`: `(constantIntIsoLowerStar e).hom`, followed by
  `(e⁻¹)_*(proEtaleUnit R Y)` and `proEtaleFunctorLowerStar` at `R_Y`, equals
  `proEtaleUnit R Y'` followed by `P_{Y'}` of `unitPullback e.hom R`. Proof:
  naturality of the comparison isomorphisms, `unit_comparisonUpperStar_pullback`
  and `ν^*` of the étale statement `etaleUnit_pullback`.
- **`extToProEtaleH_pullback`**: for `F : ModuleSheaf Y R` and
  `x ∈ Extᵠ(R_Y, F)`, the image under `extToProEtaleH R Y'` of the pullback
  `unitPullback e.hom R ∘ e^*(x)` equals the pro-étale pullback of
  `extToProEtaleH R Y F q x`. That pullback is the pushforward along `e⁻¹`,
  read through `(constantIntIsoLowerStar e).hom`, followed by
  `proEtaleFunctorLowerStar` at `F`. Proof: `mapExtComp_mapExtComp`,
  `mapExtComp_comp_mk₀_app` and `proEtaleUnit_pullback`.
