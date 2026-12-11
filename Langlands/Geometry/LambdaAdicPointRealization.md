# The realization of a tower on a separably closed point

This module constructs, for a separably closed field `k` of characteristic
different from `ℓ`, a natural comparison from the extended λ-adic module of the
global sections of a tower on `Spec k` to the degree-zero graded sections of its
ambient realization, and proves that it is an isomorphism at every tower whose
level units are isomorphisms. All declarations are in the namespace
`Langlands.Geometry.LambdaAdicRealization`; `P` is a
`CoefficientPresentation ℓ 𝒪 K` with integral stage `E = P.stage`. The derived
categories of module objects on the pro-étale site are the localizations
`HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2}`, installed as
a local instance as in `Langlands.Geometry.LambdaAdicRealization`.

## Declarations

* `ambientRealizationIsoSingleNat P X`. The natural isomorphism
  `ambientRealization P X ≅ integralLimit P X ⋙
  Mod.extendScalars (rationalizationMap P X) ⋙ DerivedCategory.singleFunctor _ 0`
  (the natural form of `ambientRealizationIsoSingle` in
  `Langlands.Geometry.LambdaAdicRealizationDegreeZero`).
* `pointModExtendScalarsIso P k`. The two-step extension of scalars
  `pointModExtendScalars ℓ k E` of the weil-conjectures package
  (\(\mathcal O_E \to E \to \overline{\mathbb Q}_\ell\)) is extension of scalars
  along `rationalizationMap P (point k).left`
  (`Mod.extendScalarsCompIsoOfEq` and `ProEtale.coefficientMap_comp`).
* Instances: `stageLift P` and `pointSectionsIntegral ℓ k E` preserve limits of
  shape `ℕᵒᵖ`.
* `towerSections k`. Global sections, applied levelwise to towers of étale
  sheaves of `𝒪`-modules on `Spec k`.
* `stageExtend P`. Extension of scalars from `Shrink 𝒪_E` to `ℚ̄_ℓ`, so that
  `stageBaseChange P = stageLift P ⋙ stageExtend P`.
* `pointRealizationMapIntegral P k`. A natural transformation
  `towerSections k ⋙ extendedLambdaModules P ⟶
  integralLimit P (point k).left ⋙ pointSectionsIntegral ℓ k E ⋙ stageExtend P`.
* `isIso_pointRealizationMapIntegral_app P k T hT`. Its component at a tower `T`
  is an isomorphism if `(levelUnit P (point k).left).app (T.obj n)` is an
  isomorphism for every `n`.
* `pointRealizationMapRational P k`. A natural transformation
  `integralLimit P (point k).left ⋙ pointSectionsIntegral ℓ k E ⋙ stageExtend P ⟶
  ambientRealization P (point k).left ⋙ gradedHom ℓ k 0`, an isomorphism at every
  tower (instance).
* `pointRealizationMap P k`. The composite natural transformation
  `towerSections k ⋙ extendedLambdaModules P ⟶
  ambientRealization P (point k).left ⋙ gradedHom ℓ k 0`.
* `isIso_pointRealizationMap_app P k T hT`. Its component at `T` is an
  isomorphism under the hypothesis of `isIso_pointRealizationMapIntegral_app`.

## Proofs

**Limit preservation.** `stageLift P` is the universe lift `ModuleCat.uliftFunctor`
(which preserves limits of every size, shrunk with `preservesLimitsOfSize_shrink`)
followed by two restrictions of scalars, which are right adjoints
(`restrictScalarsLiftEquivalence` and `ModuleCat.extendRestrictScalarsAdj`).
`pointSectionsIntegral` is the corepresentable functor `preadditiveCoyonedaObj`
followed by a restriction of scalars.

**The integral half.** `pointRealizationMapIntegral` is the composite of

1. the inverse of `limStageBaseChangeIso P`
   (`Langlands.Geometry.LambdaAdicPointScalars`), identifying the extended λ-adic
   module with the extension of the inverse limit from the integral stage;
2. the limit comparison of `stageLift P` (`preservesLimitNatIso`);
3. the limit of `pointLevelSectionsMap P k`
   (`Langlands.Geometry.LambdaAdicPointLevelSections`) applied levelwise;
4. the inverse of the limit comparison of `pointSectionsIntegral`, which
   rewrites the limit of the point sections of the integral levels as the point
   sections of `integralLimit`.

Steps 1, 2 and 4 are isomorphisms; step 3 is the image under `lim` of a natural
transformation of towers whose components are isomorphisms by
`isIso_pointLevelSectionsMap_app`.

**The rational half.** `pointRealizationMapRational` is the composite of

1. `pointSectionsExtendScalarsComparison ℓ k E` of the package (the comparison
   \(\overline{\mathbb Q}_\ell \otimes_{\mathcal O_E} \Gamma(M) \to
   \Gamma(\overline{\mathbb Q}_\ell \otimes_{\mathcal O_E} M)\)), restricted along
   `uliftScalars ℓ`;
2. `pointModExtendScalarsIso P k`;
3. the inverse of `gradedHomZeroSingleIso ℓ k`
   (`Langlands.Geometry.LambdaAdicPointStalk`);
4. the inverse of `ambientRealizationIsoSingleNat P (point k).left`.

Step 1 is an isomorphism at every module object by
`Langlands.Sheaf.pointSectionsExtendScalars` (`k` separably closed); the other
steps are isomorphisms. Hence every component is an isomorphism.

## Mathematical origin

On a geometric point the degree-zero cohomology of the λ-adic realization of a
lisse system \((F_n)\) is
\(\overline{\mathbb Q}_\ell \otimes_{\mathcal O_E} \varprojlim_n F_n\): this is
the stalk of the associated \(\overline{\mathbb Q}_\ell\)-sheaf in Deligne,
*Rapport sur la formule des traces*, SGA 4½, §2, and in the pro-étale setting of
Bhatt and Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`). The comparison here computes it as
global sections over the point, where pro-étale sections of the finite levels
are étale sections and commute with the inverse limit and the scalar extension.
