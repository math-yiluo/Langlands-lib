# Specialization of the stage maps of the Harris tower

The torsion cohomology of a level of Harris's CM tower is identified at a finite place
`v` of `F` with the cohomology of the geometric special fibre of a coefficient model, by
`cmHarrisCohomologySpecializationNatIso` of
[HarrisKottwitzAdicSpecialization](HarrisKottwitzAdicSpecialization.md). This module shows
that a morphism of scaled levels acts on these identifications as a pullback between
special fibres. Under the two specialization isomorphisms, the stage map of the morphism
becomes the mixed pullback `modelMixedPullback` of
[HarrisKottwitzPlaceModelNaturality](HarrisKottwitzPlaceModelNaturality.md) along the
induced map of geometric special fibres.

## Setting

The variables are those of
[HarrisKottwitzAdicSpecialization](HarrisKottwitzAdicSpecialization.md):

- the unitary datum `D` and the signature charts `C`;
- the pullback, tensor, Picard, duality, polarization and Weil-transition statements that
  the Harris tower takes as hypotheses;
- the adelic comparison `h`, the torsion statement `htor` and the representability
  statement `q`;
- a finite place `v` of `F`;
- `[Module.Finite ℚ A]`;
- a number field `K`, a finite-dimensional `K`-vector space `W` and an algebraic
  representation `ρ` of the base change of the rational involution to `K` on `W`;
- a finite place `ℓ` of `ℚ`;
- the relative dual scheme statements `existence` and `geometry`;
- coarse rigidity `hRigid U` at every small CM level `U`.

The coefficients are `R = HarrisCoefficientIntegers K ℓ`. A coefficient model is a
`CMHarrisCoefficientModel v (levelOver U) (systemAt U)` of
[HarrisKottwitzCoefficientModel](HarrisKottwitzCoefficientModel.md). It is a smooth
proper model over the trait at `v` of the level `U` over `F`, with finite locally constant
model coefficients compared with Harris's coefficient system `systemAt U`. The module makes
the smoothness and properness of the model local instances.

## One level

Fix a small CM level `U` and a coefficient model `M` of it.

- `cmHarrisCoefficientModel_annihilator_ne_zero` and
  `cmHarrisCoefficientModel_annihilator_isUnit` show that the annihilator of the stage-`r`
  model coefficients is a nonzero natural number and a unit in the trait ring.
- `cmHarrisCoefficientModel_geometricPullback` shows that the geometric level `X̄_U`,
  with its projection to the generic fibre followed by the generic inclusion of the model,
  is the pullback of the model to the geometric generic point
  `placeGeometricGenericPoint v`. It pastes the pullback square of the geometric tower,
  `cmGeometricSchemeTower_isPullback`, with the generic pullback square of the model.
- `cmHarrisCohomologySpecializationNatIso_hom_app` assumes a derived category for étale
  sheaves of `R`-modules on `X̄_U`, of universe `wS`, and one for `R`-modules, of
  universe `wR`. The other categories of sheaves use the standard derived category
  `HasDerivedCategory.standard`. The theorem computes the stage-`r` component of
  `cmHarrisCohomologySpecializationNatIso` in degree `degree`. It is cohomology of the
  coefficient comparison `geometricModelComparison` of
  [HarrisKottwitzGeometricModelTransition](HarrisKottwitzGeometricModelTransition.md),
  formed from the generic comparison of `M` at `r`. This is followed by the place
  specialization isomorphism `placeGeometricSpecializationIso` of the model coefficients
  at `r`. The proof unfolds the definition (`rfl` with a higher recursion limit).

## The stage maps on the special fibres

Assume a derived category of universe `wR` for `R`-modules; sheaves on the special fibres
use `HasDerivedCategory.standard`. Let `MU` and `MV` be coefficient models of small CM
levels `U` and `V`, let `Φ : MU ⟶ MV` be a morphism of the underlying model schemes over
the trait (`hΦ : Φ ≫ MV.model.hom = MU.model.hom`), let `k` be a stage and let
`a : Φ^* 𝓜V_k ⟶ 𝓜U_k` be a map of stage-`k` model coefficients.
`cmHarrisSpecialStageMap … MU MV Φ hΦ k a degree` is the map in degree `degree` from the
cohomology of the geometric special fibre of `MV` to that of `MU`, with the inverse images
of the stage-`k` model coefficients. It is `modelMixedPullback a degree` along
`placeGeometricSpecialFibreMap v MV.model.hom MU.model.hom Φ hΦ`, the induced map of
geometric special fibres.

## Stage maps

Assume a derived category of universe `wS` for étale sheaves of `R`-modules on every
geometric level `X̄_U`, and one of universe `wR` for `R`-modules. Let `f : X ⟶ Y` be a
morphism of scaled levels `CMScaledLevel D ρ ℓ` and let `k` be a stage. Let `MX` and `MY`
be coefficient models of the levels of `X` and `Y`. Assume:

- `Φ : MX ⟶ MY` is a morphism of the underlying model schemes over the trait
  (`hΦ : Φ ≫ MY.model.hom = MX.model.hom`);
- `Φ` restricts on generic fibres to the tower map of `f`
  (`hA : MX.genericInclusion ≫ Φ = (cmSchemeTower …).map f.hom ≫ MY.genericInclusion`);
- `a : Φ^* 𝓜Y_k ⟶ 𝓜X_k` is a map of stage-`k` model coefficients;
- `ha`: the restriction of `a` along the generic inclusion of `MX` is the composite of
  the comparisons of inverse images, the generic comparison of `MY` at `k`, the
  stage-`k` arithmetic coefficient transition of `f`, and the inverse of the generic
  comparison of `MX` at `k`. The arithmetic coefficient transition is the map of
  `cmHarrisScaledArithmeticGaloisCoefficientDiagram` at the arrow
  `cmScaledGaloisArrow D ℓ ρ f (𝟙 k) 1`. The hypothesis has the form of the stage
  component of `modelGenericTransition` in
  [HarrisKottwitzModelCoefficientTransition](HarrisKottwitzModelCoefficientTransition.md).

`cmHarrisScaledStageConj_specialization` then states that the stage-`k` component of
`cmHarrisScaledStageConj … degree f`, followed by the specialization isomorphism of `MX`,
equals the specialization isomorphism of `MY` followed by
`cmHarrisSpecialStageMap … MX MY Φ hΦ k a degree`.

The proof unfolds `cmHarrisSpecialStageMap` and has four steps:

1. `cmHarrisScaledStageConj_app_hom` writes the stage map as cohomology pullback along the
   geometric scheme map `T̄` of the arrow. Its coefficient map is the transition of the
   geometric coefficient diagram, which is the `CoefficientDiagram.pullback` of the
   arithmetic one.
2. The square `πX ≫ T = T̄ ≫ πY` of the geometric projections is
   `diagramProjection_square`. `T̄` lies over the geometric generic point because the
   Galois map of `1` is the identity (`cmGeometricGaloisMap_app_one`) and tower maps are
   maps over `Spec F̄`.
3. `geometricModelTransition_cohomology` turns the stage map, read through the coefficient
   comparisons, into the mixed pullback along `T̄` over `Φ`.
4. `placeGeometricSpecializationIso_modelNaturality` carries this mixed pullback through
   the place specialization isomorphisms to the mixed pullback along the special fibre
   map.

The statements are derived; no published source is followed. They are the compatibility
of specialization with the maps between levels of the tower, which is needed to compare
Hecke operators on the cohomology of the generic fibre with operators on the cohomology of
the special fibre.
