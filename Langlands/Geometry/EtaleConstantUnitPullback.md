# The section `1` of constant étale sheaves under pullback

The module `Langlands.Geometry.EtaleConstantUnitPullback` proves that the class
of the section `1` of the constant étale sheaf, lifted to `ULift R`-coefficients
and read as a morphism of abelian sheaves out of `ℤ`, is compatible with pullback
along a morphism of schemes (`etaleUnit_pullback`). The module is internal and
asserts no result from the literature. It consists of bookkeeping about units of
adjunctions, constant sheaves and terminal objects, needed to compare `Ext`
classes on the étale site with pro-étale cohomology classes (module
`Langlands.Geometry.EtaleProEtaleCohomologyComparison`).

Notation: `R : Type u` is a commutative ring, `ModuleSheaf Y R` the sheaves of
`R`-modules on the small étale site of a scheme `Y`, `R_Y = unitSheaf Y R` the
constant sheaf, `F↑ = (sheafLift R Y).obj F` the lift to coefficients
`LiftRing R = ULift R` in universe `u + 1`, and `forget = Etale.sheafForget₂`.
`ℤ` is the constant abelian sheaf with value `ULift ℤ`, and `ℤ_Y` its étale
version on `Y`. `Sheaf.constantHomEquiv hT` (weil-conjectures) sends a morphism
`ℤ ⟶ F` to its value at the section `1` over a terminal object `T`. All
declarations are in the namespace `Langlands.Geometry.EtaleConstantUnitPullback`.

## Constant sheaves and terminal objects (any site)

- `constantSheafAdj_unit_app_map`: for terminal objects `T`, `T₀` and
  `ρ : T ⟶ T₀`, the unit of `constantSheafAdj` at `T₀` followed by restriction
  along `ρ` is the unit at `T`. Proof: both units are the sheafification map
  at the respective object, and sheafification is natural.
- `homEquiv_rightAdjointUniq_hom_app`: for two adjunctions `F ⊣ G` and
  `F ⊣ G'`, the two transposes of a morphism differ by
  `rightAdjointUniq`. Proof: naturality of `rightAdjointUniq` and Mathlib's
  `unit_rightAdjointUniq_hom_app`.
- `constantHomEquiv_id_map`: the section `1` of `ℤ` at `T₀` restricts along
  `ρ : T ⟶ T₀` to the section `1` at `T`; `constantHomEquiv_eq_map`: the value
  of any `f : ℤ ⟶ F` at `T` is the restriction of its value at `T₀`. Proofs:
  `constantSheafAdj_unit_app_map`, then weil-conjectures'
  `Sheaf.constantHomEquiv_naturality` and `Sheaf.constantHomEquiv_comp`.
- `constantRingHomEquiv_id_map` and `constantHomEquiv_constantIntToRing`: the
  same for the constant sheaf of rings `Λ`, and the map
  `Sheaf.constantIntToRing : ℤ ⟶ Λ` sends `1` to `1` at every terminal object
  (by definition at the terminal object it is built from, then by restriction).

## The lift of the coefficients and pullback

For `f : Z ⟶ X`, `liftDirectImageSquare` is the commutative square
`f_* ∘ lift = lift ∘ f_*` (identity components), and `liftUpperStarMate R f`, the
comparison `f^*(F↑) ⟶ (f^* F)↑`, is its mate under `f^* ⊣ f_*` on both
coefficient rings. `unit_liftUpperStarMate` states that the lift of the unit
`F ⟶ f_* f^* F` is the unit at `F↑` followed by `f_*` of the mate (Mathlib's
`unit_mateEquiv_symm`).

`unit_app_sheafLiftUnitSheafIso_inv`: the section `1` of `(ULift R)_Y` at a
terminal object, transported along `sheafLiftUnitSheafIso` (the Library's
identification `(R_Y)↑ ≅ (ULift R)_Y`), is the lift of the section `1` of
`R_Y`. Proof: naturality of the unit and Mathlib's
`sheafComposeIso_hom_fac` (sheafification commutes with the lift), after
`constantSheafAdj_unit_app_eq` identifies units with sheafification maps.

`sectionsPullback_app_sectionsIso` and `unit_app_unitPullback`: the pullback
of global sections and the Library's map `unitPullback g R : R_Z ⟶ g^* R_Y`
(module `Langlands.Geometry.EtaleCohomologyExt`) are read at the terminal
object: the section of `g^* R_Y` attached to `unitPullback` is the pullback of
the section `1` of `R_Y`. Proofs: unfold `sectionsPullback`, then
`homEquiv_rightAdjointUniq_hom_app` for the adjunctions `sectionsAdj` and
`constantSheafAdj`.

## Pullback of the constant étale sheaf `ℤ`

- `ofNatIsoRight_unit_app`: the unit of `Adjunction.ofNatIsoRight adj e` is the
  unit of `adj` followed by `e`.
- `unit_app_upperStarConstantSheafIso`: weil-conjectures'
  `Scheme.upperStarConstantSheafIso A f : f^* A_T ≅ A_S` (for a Grothendieck
  abelian category `A` and `f : S ⟶ T`), read through the units: the global
  section `a` of `A_T`, pulled back to `S`, is the global section `a` of `A_S`.
  Proof: the isomorphism is `leftAdjointUniq` of two adjunctions; apply
  Mathlib's `unit_leftAdjointUniq_hom_app`.
- `constantIntUpperStarIso f : ℤ_{Y'} ≅ f^* ℤ_Y` for `f : Y' ⟶ Y`, the
  component of `Scheme.upperStarConstantSheafIso`, and
  `constantHomEquiv_unit_constantIntUpperStarIso`: the global section of
  `f_*(ℤ_{Y'})` given by the unit at `ℤ_Y` followed by `f_*` of
  `(constantIntUpperStarIso f).inv` restricts to the section `1` at the terminal
  object of `Y'`.

## The étale class of `1` and pullback

`etaleUnit R Y : ℤ_Y ⟶ forget((R_Y)↑)` is the map `ℤ ⟶ ULift R` of constant
sheaves (`Sheaf.constantIntToRing`) followed by `forget` of
`sheafLiftUnitSheafIso`. Its value at any terminal object is the lift of the
section `1` of `R_Y` (`constantHomEquiv_etaleUnit`, from
`constantHomEquiv_constantIntToRing` and `unit_app_sheafLiftUnitSheafIso_inv`).
`forget_lift_app_apply` and `forget_comp_lowerStar_eq` are definitional
bookkeeping for `forget`, the lift and pushforwards.

- `etaleUnit_comp_lift_unit`: `etaleUnit R Y` followed by the lift of the unit
  `R_Y ⟶ f_* f^* R_Y` equals the unit of `f^* ⊣ f_*` (abelian sheaves) at `ℤ_Y`
  followed by `f_*` of `(constantIntUpperStarIso f).inv`, `etaleUnit R Y'` and
  the lift of `unitPullback f R`. Proof: both sides are morphisms out of `ℤ_Y`;
  compare their values at the terminal object by `Sheaf.constantHomEquiv`. The
  value lies in sections over `f⁻¹(⊤)`, and restriction to the terminal object
  of `Y'` (an isomorphism) reduces the claim to
  `constantHomEquiv_unit_constantIntUpperStarIso`, `constantHomEquiv_etaleUnit`
  and `unit_app_unitPullback`.
- **`etaleUnit_pullback`**: `(constantIntUpperStarIso f).hom ≫ f^*(etaleUnit R Y)`,
  followed by the comparison `Etale.upperStarForget₂` of `f^*` with `forget` and
  `forget` of `liftUpperStarMate R f` at `R_Y`, equals
  `etaleUnit R Y' ≫ forget((unitPullback f R)↑)`. Proof: transpose under
  `f^* ⊣ f_*`, rewrite with `etaleUnit_comp_lift_unit`, and identify the
  remaining units with weil-conjectures'
  `Etale.unit_comp_lowerStar_map_upperStarForget₂Comparison` and
  `unit_liftUpperStarMate`.
