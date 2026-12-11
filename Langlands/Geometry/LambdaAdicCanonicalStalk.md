# Stalk comparison for λ-adic realization data with canonical pullbacks

This module constructs the stalk comparison `StalkComparison P D` of
`Langlands.Geometry.LambdaAdicCoherentComparisonInputs` for realization data `D`
whose pullback isomorphisms are the canonical comparisons
`realizationPullbackMap` (`D.HasCanonicalPullback`). The construction takes the
composition coherence of the finite-level pullback comparisons,
`Comparison.RespectsComposition (integralLevelComparison P)`, as a hypothesis;
`ambientPullbackMap_comp_of_integralLevel` in
`Langlands.Geometry.LambdaAdicAmbientPullbackReduction` turns it into the
composition law of `ambientPullbackMap`. All declarations are in the namespace
`Langlands.Geometry.LambdaAdicRealization`. The derived categories of module
objects on the pro-étale site are the localizations
`HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2}`, installed as a
local instance as in `Langlands.Geometry.LambdaAdicComparison`.

## Declarations

* `isIso_ambientPullbackMap_point P x` (instance). For a quasi-compact,
  quasi-separated scheme `X` and a geometric point `x : Spec Ω' ⟶ X`, the
  canonical pullback comparison `ambientPullbackMap P x` is a natural
  isomorphism, by `isIso_ambientPullbackMap_app`
  (`Langlands.Geometry.LambdaAdicCanonicalPullbackProof`).
* `towerStalkMap P x`. The natural transformation, on all towers `T` of étale
  sheaves of `𝒪`-modules on `X`, from the extended λ-adic module of the stalks
  `T ⋙ inverseImage x 𝒪 ⋙ sections` to
  `(gradedHom ℓ Ω' 0).obj (L x^* ((ambientRealization P X).obj T))`: the point
  comparison `pointRealizationMap P Ω'`
  (`Langlands.Geometry.LambdaAdicPointRealization`) at the pulled-back tower,
  followed by the inverse of `ambientPullbackMap P x`.
* `isIso_towerStalkMap_app P x T hT hℓ`. If `T ⋙ inverseImage x 𝒪` is a lisse
  reduction system and `(ℓ : 𝒪)` lies in the maximal ideal of the local ring
  `𝒪`, the component at `T` is an isomorphism.
* `towerStalkMap_comp_of_integralLevel P hc x f T`. For `f : Y ⟶ X` and
  `x : Spec Ω' ⟶ Y`, the tower stalk map at `x ≫ f` followed by the composition
  isomorphism `leftDerivedUpperStarComp` and `L x^*` of `ambientPullbackMap P f`
  equals the identification of the stalks along `inverseImageComp` followed by
  the tower stalk map at `x` of `T ⋙ inverseImage f 𝒪`.
* `canonicalStalkIso hℓ D X x`. The natural isomorphism
  `etaleStalk P x ≅ D.realize X ⋙ proEtaleStalk ℓ x 0` on lisse systems on a
  separated finite-type scheme `X` over `Ω`, with component `towerStalkMap P x`
  at the underlying tower (`canonicalStalkIso_hom_app`).
* `stalkComparisonOfIntegralLevel P hc hℓ D hD : StalkComparison P D`, with
  `stalkIso := canonicalStalkIso hℓ D`.

## Proofs

**Isomorphism.** At a lisse system `S`, `D.preservesLisse x S` says that
`S.obj ⋙ inverseImage x 𝒪` is a lisse reduction system on `Spec Ω'`, so its level
units are isomorphisms by `isIso_levelUnit_app`
(`Langlands.Geometry.LambdaAdicLevelUnits`), and
`isIso_pointRealizationMap_app` applies. The structure morphism of a separated
finite-type scheme over `Ω` makes it quasi-compact and quasi-separated
(`QuasiCompact.compactSpace_of_compactSpace`,
`quasiSeparatedSpace_of_quasiSeparated`), and `Spec Ω'` is affine.

**Pullback.** Let `φ` be `whiskerLeft T (inverseImageComp 𝒪 f x).inv` followed by
the associator, a morphism of towers on `Spec Ω'`. Naturality of
`pointRealizationMap` at `φ` moves the identification of stalks past the point
comparison, turning it into `(gradedHom ℓ Ω' 0).map ((ambientRealization P _).map φ)`.
The remaining identity
`(ambientRealization P _).map φ ≫ (ambientPullbackMap P x)⁻¹ =
(ambientPullbackMap P (x ≫ f))⁻¹ ≫ leftDerivedUpperStarComp ≫ L x^* (ambientPullbackMap P f)`
is `ambientPullbackMap_comp_of_integralLevel` at `(x, f)` after cancelling the
inverses.

For `stalkPullback`, `D.HasCanonicalPullback` replaces `(D.pullbackIso f).hom` by
`realizationPullbackMap`, whose component is `ambientPullbackMap P f.left` at the
underlying tower. `proEtaleStalkComp` is `gradedHom` of
`leftDerivedUpperStarComp` followed by `L x^*` of
`boundedConstructibleUpperStarCompatibility`, whose components are identities;
`etaleStalkComp` is `extendedLambdaModules P` of the identification along
`inverseImageComp`. The field is then `towerStalkMap_comp_of_integralLevel` at
`S.obj`.

## Mathematical origin

The stalk of the \(\overline{\mathbb Q}_\ell\)-sheaf attached to a lisse
\(\lambda\)-adic system \((F_n)\) at a geometric point \(x\) is
\(\overline{\mathbb Q}_\ell \otimes_{\mathcal O_E} \varprojlim_n (F_n)_x\), and
this identification is compatible with pullback: Deligne, *Rapport sur la
formule des traces*, SGA 4½, §2; Bhatt and Scholze, *The pro-étale topology for
schemes*, §6.8 (`bhatt-scholze-2015-proetale-topology`). Here the stalk on the
realization side is the degree-zero cohomology of the derived pullback along
`x`, and the comparison passes through the canonical pullback comparison along
`x` and the computation of the realization on the point.
