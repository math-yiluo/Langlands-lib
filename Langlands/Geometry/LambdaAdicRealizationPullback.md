# The canonical pullback comparison of the λ-adic realization

This module constructs, for a morphism of schemes `f : Y ⟶ X`, the canonical
comparison between the pullback of the ambient realization
`ambientRealization P X` (module `Langlands.Geometry.LambdaAdicRealization`)
and the ambient realization of the pulled-back reduction system. It contains
constructions and the lemmas they need. It does not claim that the comparison
is an isomorphism.

Throughout, `P : CoefficientPresentation ℓ 𝒪 K` is a coefficient
presentation, \(E\) its stage, and \(\mathcal O_E\) the ring of integers of
\(E\), written `PadicAlgCl.integers ℓ P.stage.1` in Lean. The module uses the
same local `HasDerivedCategory` instance for module objects on the pro-étale
site as `Langlands.Geometry.LambdaAdicRealization`.

## Levels after the universe lift

* `levelCoefficients P` is `ULift (PadicAlgCl.integers ℓ P.stage.1)`, the
  discrete coefficients of the levels in universe `u + 1`.
  `levelRingEquiv P : levelCoefficients P ≃+* ULift 𝒪` comes from
  `P.integerEquiv`.
* `levelTail P X` is the part of `integralLevel P X` after the universe lift.
  It is the comparison pullback `ν^*` from the small étale site to the
  pro-étale site (`ProEtale.comparisonUpperStar`), then restriction of
  scalars along `levelRingEquiv P`, then the inverse of
  `Sheaf.modConstRingSheafEquivalence` (sheaves of modules as module objects
  over the constant ring sheaf), then extension of scalars along
  `discreteToIntegral P X`.
* `integralLevel_eq` says that `integralLevel P X` equals
  `EtaleCoefficientUniverseLift.sheafLift 𝒪 X ⋙ levelTail P X`. This holds by
  definition.
* `levelTailRight P X` composes the four right adjoints in the opposite order.
  `levelTailAdjunction P X : levelTail P X ⊣ levelTailRight P X` is the
  composite of the four adjunctions.
* `discreteModules P Z` is restriction of scalars along `discreteToIntegral`,
  followed by the passage to sheaves of `levelCoefficients P`-modules.

## The scalars of the pushforward

Take an integral module object `M` on `Y`. Two sheaves of
`levelCoefficients P`-modules on `X` are attached to it:

* `pushforwardDiscrete P f`: push forward as a module object along `f`
  (`lowerStar` over `Profinite.integersRingObj ℓ P.stage`), then apply
  `discreteModules P X`;
* `discretePushforward P f`: apply `discreteModules P Y`, then push forward
  the sheaf of modules (`ProEtale.lowerStar`).

Over `U` both have as sections the sections of `M` over the pullback of `U`.
`PushforwardScalarsAgree P f` is the proposition that the two actions of
`levelCoefficients P` on these sections agree. The theorem
`pushforwardScalarsAgree P f` proves it, in four steps:

1. `levelSmul_eq_globalSmul`: on the sections of `discreteModules P Z` applied
   to `N`, the element \(t\) acts as the global section
   `Sheaf.constRingSheafSection _ t ≫ discreteToIntegral P Z` acts on `N`.
   This follows from the package lemmas `Sheaf.modSmul_modToPresheafMod` and
   `Mod.globalSmul_comap`.
2. `constRingSheafSection_comp_discreteToIntegral`: this global section is
   the image, under pullback from the point (`ProEtale.upperStarFromPoint Z`),
   of the constant global section `constSection P t` of the condensed ring
   \(\underline{\mathcal O_E}\). This is the package lemma
   `ProEtale.constRingSheafSection_comp_constRingSheafToCondensedRingObj`.
3. `constRingSheafSection_comp_condensedPushforwardHom`: the sections on `X`
   and on `Y` correspond under the unit \(\eta_f\colon\Lambda_X\to f_*\Lambda_Y\)
   (`ProEtale.condensedPushforwardHom`). This is the package lemma
   `ProEtale.ε_comp_map_comp_condensedPushforwardHom`.
4. `globalSmul_lowerStar_of_comp`: if the global sections `σX` and `σY`
   correspond under \(\eta_f\), then the action of `σX` on `f_* M` is the
   pushforward of the action of `σY` on `M`. This follows from
   `Mod.globalSmul_comap` and `Mod.globalSmul_mapMod`.

The same argument appears in the package's
`ProEtale.lowerStarFiniteCoefficientModEquivalenceIso`, which treats finite
discrete coefficient rings. Here the coefficients are \(\mathcal O_E\) and
the condensed ring is \(\underline{\mathcal O_E}\).

## The levelwise pullback comparison

* `pushforwardDiscreteIso P f : pushforwardDiscrete P f ≅ discretePushforward P f`
  is the identity on sections. It is linear by `pushforwardScalarsAgree`.
* `levelTailRightPushforwardIso P f` identifies
  `lowerStar _ f ⋙ levelTailRight P X` with
  `levelTailRight P Y ⋙ Etale.lowerStar _ f`. It combines
  `pushforwardDiscreteIso` with `ProEtale.lowerStarCompComparisonLowerStarIso`,
  the compatibility of `ν_*` with pushforward.
* `levelTailUpperStarIso P f` is the conjugate isomorphism
  (`conjugateIsoEquiv`) of the left adjoints:
  `Etale.upperStar _ f ⋙ levelTail P Y ≅ levelTail P X ⋙ upperStar _ f`.
* `integralLevelUpperStarIso P f` identifies
  `integralLevel P X ⋙ upperStar (Profinite.integersRingObj ℓ P.stage) f`
  with `EtaleInverseImage.inverseImage f 𝒪 ⋙ integralLevel P Y`. It combines
  `levelTailUpperStarIso` with
  `EtaleCoefficientUniverseLift.inverseImageLiftUpperStarIso` (module
  `Langlands.Geometry.EtaleCoefficientUniverseLiftInverseImage`).

## The ambient comparison

* `limitPostNatTrans G : lim ⋙ G ⟶ (whiskeringRight J C D).obj G ⋙ lim` is the
  canonical map `limit.post` from \(G(\lim F)\) to \(\lim(F\circ G)\),
  natural in `F`.
* `singleUpperStarIso P f` says that placing a module object in degree zero
  commutes with the derived pullback of integral module objects. It is built
  from `leftDerivedUpperStarIsoMapDerivedCategory` and
  `Functor.mapDerivedCategorySingleFunctor`.
* `ambientPullbackMap P f` is a natural transformation from
  `ambientRealization P X ⋙ L((f)^*⟦Profinite.padicAlgClRingObj ℓ⟧)` to
  `(whiskeringRight _ _ _).obj (inverseImage f 𝒪) ⋙ ambientRealization P Y`.
  It is the composite of four maps:
  1. the inverse of `derivedUpperStarExtendScalarsIso P.condensedMap f`
     (derived pullback commutes with derived extension of scalars);
  2. `singleUpperStarIso P f`;
  3. `limitPostNatTrans` for the pullback of integral module objects;
  4. the limit of `integralLevelUpperStarIso P f`.

  In formulas this is the map
  \(f^*(\overline{\mathbb Q}_\ell\otimes^L\lim_n F_n)\to
  \overline{\mathbb Q}_\ell\otimes^L\lim_n f^*F_n\). Only the third map can
  fail to be an isomorphism.
* `realizationPullbackMap g hX hY hL` restricts `ambientPullbackMap P g.left`
  to lisse systems. Here `g : Y.base ⟶ X.base` is a morphism of separated
  finite-type schemes over a field `Ω`. `hX` and `hY` are the
  bounded-constructibility hypotheses of `realizationFunctor`, and `hL` makes
  `systemPullback g.left hL` defined. The map goes from
  `realizationFunctor P X.base.left hX ⋙ ordinaryPullback ℓ g` to
  `systemPullback g.left hL ⋙ realizationFunctor P Y.base.left hY`. Its
  component at `S` is `ambientPullbackMap P g.left` at `S.obj`; this
  typechecks because `ordinaryPullback ℓ g` is the restriction of the derived
  pullback to bounded constructible complexes.

## Mathematical origin

In Deligne's *Rapport sur la formule des traces*, SGA 4½, Definition 2.1
(printed p. 82, `deligne-1977-sga4-half-cohomologie-etale`), a
\(\mathbb Z_\ell\)-sheaf is a projective system of sheaves \((F_n)\); it
is lisse if the \(F_n\) are locally constant. The Library's reduction systems
follow this, and `systemPullback` pulls a system back level by level. Bhatt
and Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`, PDF pp. 58–60), work on the
pro-étale site. Proposition 6.8.4(1) there identifies lisse
\(\mathcal O_E\)-sheaves with compatible systems of lisse
\(\mathcal O_E/\varpi^n\)-sheaves. The limit \(\lim_n \nu^*F_n\) of the
levels of a lisse system is the corresponding lisse sheaf. The comparison
constructed here is the canonical map from the pullback of this limit to the
limit of the pullbacks of the levels. It is composed with the identification
of the pulled-back levels, and everything is extended to
\(\overline{\mathbb Q}_\ell\). The levelwise identification uses only that
pullbacks are left adjoint to pushforwards: by uniqueness of adjoints it is
the conjugate of the compatibility of the pushforwards.
