# Sections of the finite levels over a point

This module compares, over the point `Spec k`, the global sections of an étale
sheaf of `𝒪`-modules with the global sections of its integral module object
`(integralLevel P (point k).left).obj N` on the pro-étale site. All declarations
are in the namespace `Langlands.Geometry.LambdaAdicRealization`; `P` is a
`CoefficientPresentation ℓ 𝒪 K` with integral stage `E = P.stage`, and
`pointSectionsIntegral ℓ k E` is the global sections functor `Hom(𝟙, -)` on
module objects over \(\underline{\mathcal O_E}\) on the point, from the
weil-conjectures package (`TraceFormula.PointFiberFunctorIntegral`).

`integralLevel P X` is the composite of the universe lift
`EtaleCoefficientUniverseLift.sheafLift 𝒪 X` with `levelTail P X` (comparison
pullback `ν^*` to the pro-étale site, change of rings along `levelRingEquiv P`,
the equivalence with module objects over the constant ring sheaf, and extension
of scalars along `discreteToIntegral P X`). `levelTail P X` has the right adjoint
`levelTailRight P X` through `levelTailAdjunction P X`
(`Langlands.Geometry.LambdaAdicRealizationPullback`).

## Declarations

* `pointLevelScalars P`. The ring map `Shrink 𝒪_E →+* ULift 𝒪` (through
  `PadicAlgCl.shrinkRingEquiv`, `ULift.ringEquiv` and `levelRingEquiv P`) that
  compares the scalars of `pointSectionsIntegral` with those of étale sheaves of
  `ULift 𝒪`-modules.
* `pointEtaleSections k`. Sections over the terminal object `Spec k` of the small
  étale site, for sheaves of `ULift 𝒪`-modules.
* `pointSectionsLevelAddEquiv P k M`, `pointSectionsLevelAddEquiv_smul`,
  `pointSectionsLevelIso P k`. For an integral module object `M` on the point,
  `Hom(𝟙, M)` is additively the value of the underlying abelian sheaf at the
  terminal object, which is the sections over the point of
  `(levelTailRight P _).obj M`; this is linear along `pointLevelScalars P` and
  natural, giving
  `pointSectionsIntegral ℓ k E ≅ levelTailRight P _ ⋙ pointEtaleSections k ⋙
  ModuleCat.restrictScalars (pointLevelScalars P)`.
* `pointSectionsEvalIso k`. Global sections of an étale sheaf of `𝒪`-modules on
  the point are its sections over the terminal object `Spec k`.
* `pointLevelSectionsMap P k`. The natural transformation
  `EtaleDerivedSections.sections (point k).left 𝒪 ⋙ coefficientLift 𝒪 ⋙
  ModuleCat.restrictScalars (pointLevelScalars P) ⟶
  integralLevel P (point k).left ⋙ pointSectionsIntegral ℓ k E`: the sections
  over the point of the unit of `levelTailAdjunction` at the lifted sheaf,
  followed by `pointSectionsLevelIso`.
* `isIso_levelTailAdjunction_unit_app X N hN`. The unit of `levelTailAdjunction`
  at the universe lift of `N` is an isomorphism whenever
  `(levelUnit P X).app N` is.
* `isIso_pointLevelSectionsMap_app P k N hN`. Under the same hypothesis on the
  point, the component of `pointLevelSectionsMap` at `N` is an isomorphism.

## Proofs

**Sections and the abelian sheaf.** `pointSectionsLevelAddEquiv` composes the
package's `Mod.regularHomAddEquiv` (morphisms from the regular module are
morphisms of the underlying abelian sheaves from the monoidal unit) with
`Sheaf.unitHomEvalAddEquiv` at the terminal object
`Scheme.ProEt.isTerminalMkId`. For linearity, the action of `a` on `Hom(𝟙, M)`
is precomposition with the global section of \(\underline{\mathcal O_E}\) given
by the constant `a`; `Mod.one_comp_regularLift_comp_hom` and
`Sheaf.unitHomEval_comp` turn it into the global action `Mod.globalSmul`, and
`levelSmul_eq_globalSmul` with `constRingSheafSection_comp_discreteToIntegral`
identifies that with the action on the sections of `levelTailRight`.
Naturality is `Sheaf.unitHomEval_comp`.

**The unit.** `levelTailAdjunction` is the composite of four adjunctions. The
unit of the comparison adjunction `ν^* ⊣ ν_*` is an isomorphism because `ν^*` is
fully faithful (`ProEtale.isIso_comparisonAdjunction_unit`). The change of rings
along a ring isomorphism and the module-object equivalence have invertible units
(the first checked on underlying presheaves, where `sheafToPresheaf` reflects
isomorphisms). The last unit is the unit of `Mod.extendRestrictAdjunction
(discreteToIntegral P X)`, which is `(levelUnit P X).app N` by definition. So
the composite unit is an isomorphism, and `isIso_pointLevelSectionsMap_app`
follows since the other two factors of `pointLevelSectionsMap` are isomorphisms.

## Mathematical origin

For a finite level \(F_n\) of a lisse \(\mathcal O_E\)-sheaf (a sheaf of
\(\mathcal O_E/\ell^{n+1}\)-modules), Bhatt and Scholze, *The pro-étale topology
for schemes*, Lemma 6.8.2 and Proposition 6.8.4
(`bhatt-scholze-2015-proetale-topology`), identify \(\nu^* F_n\) with
\(\underline{\mathcal O_E} \otimes \nu^* F_n\) and compute pro-étale sections of
\(\nu^* F_n\) by étale sections. The hypothesis that the level unit is an
isomorphism is the form of this identification used in
`Langlands.Geometry.LambdaAdicRealization`; for lisse reduction systems it is
`isIso_levelUnit_app` in `Langlands.Geometry.LambdaAdicLevelUnits`.
