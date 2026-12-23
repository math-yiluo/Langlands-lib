# Transitivity of the finite descent maps in a tower of fields

`Langlands.Endoscopy.Cover.finiteFieldChange_via_pullbackComparison` proves `FiniteFieldChangeStatement` of
[`Langlands.Endoscopy.Cover.FiniteDescent`](FiniteDescent.md), whose page explains the
definitions and gives the sources. For fields `F ⊆ E ⊆ E' ⊆ K` (all four scalar towers), `E`
and `E'` normal over `F` and a commutative group scheme `T` over `F`, it shows

1. `characterExtension F E' K T ∘ characterExtension F E E' T = characterExtension F E K T`;
2. `cocharacterLattice.towerExtension F E' K T ∘ cocharacterLattice.towerExtension F E E' T =
   cocharacterLattice.towerExtension F E K T`;
3. `chiRestriction F E E' T (chiRestriction F E' K T χ) = chiRestriction F E K T χ` for every
   `χ`;
4. `finiteWeilMap F E E' (finiteWeilMap F E' K q) = finiteWeilMap F E K q` for every group `W`
   and `q : W →* (K ≃ₐ[F] K)`.

Parts 1 and 2 are the functoriality of base change along `Spec K → Spec E' → Spec E → Spec F`,
part 4 the transitivity of restriction of automorphisms of normal extensions. No splitting or
finiteness hypothesis on `T` or on the fields is used; normality of `E` and `E'` enters only
through the definition of `finiteWeilMap`.

## Notation

The proof of parts 1 and 2 works for arbitrary schemes `S₃ → S₂ → S₁ → B`, with structure maps
`bᵢ : Sᵢ → B`, transition maps `j₁₂`, `j₂₃`, `j₁₃` and equalities `j₁₂ ≫ b₁ = b₂`,
`j₂₃ ≫ b₂ = b₃`, `j₁₃ ≫ b₁ = b₃`, `j₂₃ ≫ j₁₂ = j₁₃`. Write

- `T_i` for the pullback of `T` along `bᵢ`;
- `j^*(f)` for the base change `(CommGroupScheme.baseChange j).map f` of a homomorphism `f`;
- `β_j(χ)` for `characterLattice.baseChange j _ χ` (base change followed by the identification
  of the base change of `𝔾_m`) and `β_j(ν)` for `cocharacterLattice.baseChange j _ ν`;
- `c₁₂ : (T_1)_{j₁₂} ≅ T_2`, `c₂₃ : (T_2)_{j₂₃} ≅ T_3`, `c₁₃ : (T_1)_{j₁₃} ≅ T_3` for the
  comparisons `Descent.commPullbackComparison` of iterated with direct pullbacks of `T`, and
  `c' : ((T_1)_{j₁₂})_{j₂₃} ≅ (T_1)_{j₁₃}` for the comparison of `T_1` along
  `S₃ → S₂ → S₁`.

## Pullback comparisons

- `towerIsoOf_eq_commPullbackComparison_symm`: the isomorphism
  `StarActionFiniteStage.towerIsoOf b j T c hc : T_c ≅ (T_b)_j`, through which
  `towerCharacterOf` and `towerExtension` are defined, is the inverse of
  `Descent.commPullbackComparison b j c hc T`. After substituting `c = j ≫ b`, both are built
  from `baseChangeCompIso b j` and an `eqToIso` of a reflexive equality, and `simp` unfolds
  them.
- `commPullbackComparison_tower`: `j₂₃^*(c₁₂) ≫ c₂₃ = c' ≫ c₁₃`, the two identifications of
  `((T_1)_{j₁₂})_{j₂₃}` with `T_3`. This is the Library's `Dynamic.pullbackComparison_tower` for
  the underlying group schemes, read in the additive notation of `CommGroupScheme`.

## Characters

`towerCharacterOf_towerCharacterOf` proves part 1 in this generality. By the first lemma the
tower map of a character `χ` of `T_1` is `towerCharacterOf b₁ j₁₂ T b₂ h₁₂ χ = c₁₂⁻¹ ≫ β_{j₁₂}(χ)`.
Composing twice and taking the inner comparison out of the base change with
`characterLattice.baseChange_precomp` gives

`c₂₃⁻¹ ≫ j₂₃^*(c₁₂⁻¹) ≫ β_{j₂₃}(β_{j₁₂}(χ))`.

The Library's `Descent.characterBaseChange_tower` rewrites `β_{j₂₃}(β_{j₁₂}(χ))` as
`c' ≫ β_{j₁₃}(χ)`. By `commPullbackComparison_tower`, `c' = j₂₃^*(c₁₂) ≫ c₂₃ ≫ c₁₃⁻¹`, and the
composite collapses to `c₁₃⁻¹ ≫ β_{j₁₃}(χ)`, the tower map along `j₁₃`.

## Cocharacters

`towerExtension_eq_comp` writes the extension of a cocharacter as `β_j(ν) ≫ c`: this is the
definition of `towerExtension` as `cocharacterLattice.congr` of the inverse of `towerIsoOf`,
combined with the first lemma. `cocharacterBaseChange_tower_tower` is then the dual
computation: `cocharacterLattice.baseChange_comp` gives

`β_{j₂₃}(β_{j₁₂}(ν) ≫ c₁₂) ≫ c₂₃ = β_{j₂₃}(β_{j₁₂}(ν)) ≫ j₂₃^*(c₁₂) ≫ c₂₃`,

`commPullbackComparison_tower` turns the right side into `β_{j₂₃}(β_{j₁₂}(ν)) ≫ c' ≫ c₁₃`, and
`Descent.cocharacterBaseChange_tower` identifies `β_{j₂₃}(β_{j₁₂}(ν)) ≫ c'` with `β_{j₁₃}(ν)`.

## The statement

In `finiteFieldChange_via_pullbackComparison` the schemes are `Spec F`, `Spec E`, `Spec E'`, `Spec K` and the maps are
the `algebraBaseMap`s. The equalities `j₁₂ ≫ b₁ = b₂`, `j₂₃ ≫ b₂ = b₃` and `j₁₃ ≫ b₁ = b₃` are
those built into `characterExtension` and `towerExtension` (instances of
`Lie.algebraBaseMap_tower` for `F ⊆ E ⊆ E'`, `F ⊆ E' ⊆ K`, `F ⊆ E ⊆ K`), and
`j₂₃ ≫ j₁₂ = j₁₃` is `Lie.algebraBaseMap_tower` for `E ⊆ E' ⊆ K`. Part 1 is
`towerCharacterOf_towerCharacterOf`, since `characterExtension` is `towerCharacterOf` by
definition, and part 2 is `cocharacterBaseChange_tower_tower` after rewriting the three
extensions with `towerExtension_eq_comp`.

Part 3 follows from part 1: both sides evaluate `χ` at the extension of `α` to `K`, and at the
image of `x ∈ E^×` in `K^×`, using `algebraMap E' K ∘ algebraMap E E' = algebraMap E K`
(`IsScalarTower.algebraMap_apply`).

Part 4 is checked after the injective map `algebraMap E K`: for `w ∈ W` and `x ∈ E`, both
`((q w)|_{E'})|_E (x)` and `(q w)|_E (x)` map to `q w (x)` by
`AlgEquiv.restrictNormal_commutes`, applied once on the right and twice (through `E'`) on the
left.
