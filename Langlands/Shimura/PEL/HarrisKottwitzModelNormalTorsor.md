# The torsor of a normal inclusion of levels on the integral models

## Setting

The variables are those of the Harris CM tower modules (as in `HarrisKottwitzCoefficientModel`):
the unitary datum `D`, the signature charts `C`, the statements `preservation` … `htor`
used to build the tower, the representability witness `q`, a finite place `v` of the CM field
`F`, the algebraic representation `ρ`, a rational coefficient prime `ℓ`, the dual-scheme
statements `existence` and `geometry`, and the rigidity witnesses `hRigid`. As there,
`levelOver U` is the level scheme of `U` over `Spec F`, `schemes` the scheme tower
(`cmSchemeTower … q`), and `systemAt U` the torsion coefficient system of level `U`. A
`CMHarrisCoefficientModel v (levelOver U) (systemAt U)` is a smooth proper model of the level
scheme over the trait ring `CMIntegralTraitRing v` (the valuation ring of `F` at `v`) with a
generic inclusion whose square with the generic point of the trait is a pullback
(`genericPullback`), and coefficient models.

For a normal inclusion `V ≤ U` of small levels, the arithmetic torsor
`cmNormalGeometricTorsor_of_dominantCriterion … U V hVU q existence geometry (hRigid U)
DominantUnramifiedEtaleProof.dominantUnramifiedEtale` (module
`HarrisTaylorCMNormalSmoothTorsor`) is a finite geometric `U / V`-torsor over the level scheme
of `U`. Its total scheme is the level scheme of `V`, its structure map is the tower map of the
inclusion, and the class of `g ∈ U` acts by the tower map of the inverse right translation
`smallCMNormalInverseArrow D U V hVU g`.

## Data

- `U V : SmallCMLevel D`, with coefficient models `MU` of level `U` and `MV` of level `V`.
- `Ψ : MV.model.left ⟶ MU.model.left`, finite (`[IsFinite Ψ]`) and étale (`[Etale Ψ]`), over
  the trait: `hΨ : Ψ ≫ MU.model.hom = MV.model.hom`.
- `hVU : V.obj.subgroup ≤ U.obj.subgroup` and
  `hΨg : MV.genericInclusion ≫ Ψ = (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion`:
  on generic fibres, `Ψ` is the tower map of the inclusion.
- From the deck action on: normality of `V` in `U` (an instance), a family
  `φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left)` with
  `hφ : ∀ γ, φ γ ≫ Ψ = Ψ`, and
  `hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
  (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion`: on generic
  fibres, `φ` of the class of `g` is the tower map of the inverse right translation by `g`.

## Results

- `cmHarrisCoefficientModel_traitPullback`: the generic-fibre square of a coefficient model,
  with the generic point of the trait written as the spectrum of the inclusion
  `CMIntegralTraitRing v → F`. This is `genericPullback` up to unfolding
  `cmIntegralTraitGenericMap`, in the form used by the trait-model results of
  `TraitModelDeckAction`.
- `cmHarrisModelNormalCover`: `Ψ` as a finite étale cover (`Cover`) of the model of `U`; its
  total scheme is `MV.model.left` and its structure map is `Ψ` (simp lemmas
  `cmHarrisModelNormalCover_left`, `cmHarrisModelNormalCover_hom`).
- `cmHarrisModelNormal_isPullback` (from `hΨ`, `hΨg`): the square formed by
  `MV.genericInclusion`, the tower map of the inclusion, `Ψ` and `MU.genericInclusion` is a
  pullback. Proof: the tower map of the inclusion lies over `Spec F` and `Ψ` over the trait, so
  pasting this square on the generic-fibre pullback square of `MU` gives the generic-fibre
  pullback square of `MV`, and pullback cancellation (`IsPullback.of_bot`) applies.
- `cmHarrisModelNormal_deck_generic` (from `hjφ`): for every `γ ∈ U / V`,
  `MV.genericInclusion ≫ φ γ` is the deck transformation of `γ` on the arithmetic torsor
  followed by `MV.genericInclusion`. Proof: induction on the quotient; for the class of `g`
  the deck transformation is by definition the tower map of the inverse right translation by
  `g`.
- `cmHarrisModelNormalAction : Action (Cover MU.model.left) (SmallCMResidualGroup D U V)`: the
  action `modelDeckAction` (module `TraitModelDeckAction`) of the arithmetic torsor on the
  cover `Ψ`, with endomorphisms `φ`. It uses the smoothness of the model of `U`, the trait
  square `cmHarrisCoefficientModel_traitPullback`, the pullback square
  `cmHarrisModelNormal_isPullback`, `hφ` and `cmHarrisModelNormal_deck_generic`.
- `cmHarrisModelNormalTorsor`: the same action as an action on an étale scheme over the model
  of `U` (image under `coverToEtale`). Its total scheme is `MV.model.left`, its structure map
  `Ψ`, and `γ` acts by `φ γ` (simp lemmas `cmHarrisModelNormalTorsor_V_left`, `_V_hom`,
  `_ρ_left`, all by definition).
- `cmHarrisModelNormalTorsor_isFiniteGeometricTorsor`: the model torsor is a finite geometric
  `U / V`-torsor over the model of `U`. This is `modelDeckAction_isFiniteGeometricTorsor`
  applied to the torsor property of the arithmetic torsor.
- `cmHarrisSpecialNormalTorsor : Action (placeGeometricSpecialFibre v MU.model.hom).Etale
  (SmallCMResidualGroup D U V)`: the action `placeSpecialAction` (module
  `HarrisKottwitzPlaceSpecialTorsor`) of the model torsor, with structure map `MV.model.hom` of
  its total scheme (`hΨ`). Its total scheme is the geometric special fibre of the model of `V`
  (`cmHarrisSpecialNormalTorsor_V_left`). Its projection is the map of geometric special
  fibres induced by `Ψ` (`cmHarrisSpecialNormalTorsor_proj`). The deck transformation of `γ` is
  the map of geometric special fibres induced by `φ γ` (`cmHarrisSpecialNormalTorsor_deck`).
  All three hold by definition.
- `cmHarrisSpecialNormalTorsor_isFiniteGeometricTorsor`: the special torsor is a finite
  geometric `U / V`-torsor over the geometric special fibre of the model of `U`
  (`placeSpecialAction_isFiniteGeometricTorsor`).

## Use

The trace along the arithmetic or geometric torsor of `V ≤ U` is half of a Hecke operator on
the cohomology of the tower. The special torsor is the torsor on the geometric special fibres
along which the corresponding trace is taken on the special fibre, through the specialization
isomorphisms of the models of `U` and `V`.
