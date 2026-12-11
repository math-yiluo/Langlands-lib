# Extending the inverse limit from the integral stage to ℚ̄_ℓ

This module identifies `extendedLambdaModules P` with the inverse limit
followed by extension of scalars from the integral stage
\(\mathcal O_E\) (`E = P.stage`) to \(\overline{\mathbb Q}_\ell\), naturally in
the tower. All declarations are in the namespace
`Langlands.Geometry.LambdaAdicRealization`; `P` is a
`CoefficientPresentation ℓ 𝒪 K`, with coefficient embedding
`P.embedding : K →+* ℚ̄_ℓ`.

For a tower `D` of `𝒪`-modules, `extendedLambdaModules P` is
`ULift (ℚ̄_ℓ ⊗_K (K ⊗_𝒪 lim D))` (`Langlands.Geometry.LambdaAdicRealization`).
The integral side views an `𝒪`-module `V` as a module over
`Shrink 𝒪_E` through `pointLevelScalars P`
(`Langlands.Geometry.LambdaAdicPointLevelSections`) and extends scalars along
`PadicAlgCl.integersToULift ℓ E : Shrink 𝒪_E →+* ULift ℚ̄_ℓ`.

## Declarations

* `pointLevelScalarsInv P x`, `pointLevelScalars_inv`. An inverse of
  `pointLevelScalars P` on elements.
* `integersToULift_down P r`. The two maps from the integral stage to
  `ℚ̄_ℓ` agree: `integersToULift` and the composite through `𝒪`, `K` and
  `P.embedding` (this is `P.commutes`).
* `lambdaBaseChange P`. The functor `V ↦ ULift (ℚ̄_ℓ ⊗_K (K ⊗_𝒪 V))` on
  `𝒪`-modules, and `extendedLambdaModulesIso P :
  extendedLambdaModules P ≅ lim ⋙ lambdaBaseChange P` (componentwise the
  identity).
* `lambdaTmul` and its lemmas. Pure tensors `q ⊗ z` in `lambdaBaseChange`, with
  `lambdaTmul_one_smul`: `q ⊗ (1 ⊗ x v) = (x q) ⊗ (1 ⊗ v)` for `x : 𝒪`.
* `stageLift P = coefficientLift 𝒪 ⋙ ModuleCat.restrictScalars (pointLevelScalars P)`
  and `stageBaseChange P = stageLift P ⋙ ModuleCat.extendScalars (integersToULift ℓ E) ⋙
  ModuleCat.restrictScalars (uliftScalars ℓ)`, with pure tensors `stageTmul`,
  lifted elements `stageUp` and their lemmas.
* `stageBaseChange_induction`, `lambdaBaseChange_induction`. Induction on pure
  tensors.
* `stageToLambdaLinear P V`, `lambdaToStageLinear P V`. Mutually inverse
  `ℚ̄_ℓ`-linear maps `c ⊗ v ↦ c ⊗ (1 ⊗ v)` and `q ⊗ (b ⊗ v) ↦ q·b ⊗ v`
  (`lambdaToStage_comp_stageToLambda`, `stageToLambda_comp_lambdaToStage`).
* `stageBaseChangeIso P : stageBaseChange P ≅ lambdaBaseChange P`.
* `limStageBaseChangeIso P : lim ⋙ stageBaseChange P ≅ extendedLambdaModules P`.

## Proofs

The forward map is defined by `TensorProduct.liftAddHom` over `Shrink 𝒪_E`; it is
balanced because an element `r` of the integral stage acts on `V` through
`pointLevelScalars P r ∈ 𝒪` and on `ℚ̄_ℓ` through `integersToULift`, and these
agree after `P.embedding` by `integersToULift_down`. The inverse is built in two
stages: `lambdaToStageInner` on `K ⊗_𝒪 V`, balanced over `𝒪` by
`pointLevelScalarsInv`, and then the extension along `P.embedding`, which is
balanced over `K` because `lambdaToStageInner` is `K`-semilinear
(`lambdaToStageInner_smul`). Both composites are the identity on pure tensors,
hence everywhere by the induction principles. Naturality in `V` is checked on
pure tensors. `limStageBaseChangeIso` whiskers `stageBaseChangeIso` by `lim` and
composes with `extendedLambdaModulesIso`.

## Mathematical origin

For an \(\mathcal O\)-module \(V\) and the coefficient field \(K\) embedded in
\(\overline{\mathbb Q}_\ell\),
\(\overline{\mathbb Q}_\ell \otimes_{\mathcal O_E} V \cong
\overline{\mathbb Q}_\ell \otimes_K (K \otimes_{\mathcal O} V)\) by
associativity of the tensor product, the two maps from \(\mathcal O_E\) to
\(\overline{\mathbb Q}_\ell\) being equal. This is the passage from a
\(\lambda\)-adic system to its \(\overline{\mathbb Q}_\ell\)-module in
Deligne, *Rapport sur la formule des traces*, SGA 4½, §2, and in Bhatt and
Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`). The isomorphism here holds for every
`𝒪`-module, with no finiteness hypothesis.
