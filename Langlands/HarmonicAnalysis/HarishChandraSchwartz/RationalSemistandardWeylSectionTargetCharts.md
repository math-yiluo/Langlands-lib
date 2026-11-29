# Target compact charts of actual semistandard Weyl fiber comparisons

Waldspurger, [*La formule de Plancherel pour les groupes p-adiques*](https://doi.org/10.1017/S1474748003000082), IV.1, pp. 275–278, describes the fixed compact realizations of the induced coefficient spaces. This module is the target-side counterpart of `RationalSemistandardWeylSectionCharts`. It reads the intrinsic compact picture of the target orbit representative of the conjugate base representation `conjugateBase hP K n π` in the dynamic compact chart of the conjugated base inducing object. It then shows that this reading does not depend on the target torus coordinate. Throughout, `g` is the compact lift point `compactPoint hP K n` and `χg` is the conjugated cocharacter.

## The inverse compact chart

`ActualConjugateLeviCoherence.fiberEval_compactTensorEquiv_symm` is a generic lemma over an abstract cocharacter, stated with the dynamic instances. It says that the untwisted value of the inverse compact tensor chart `compactTensorEquiv`, at a compact point, is the compact value. It follows from `compactEval_compactTensorEquiv` and `LinearEquiv.apply_symm_apply`.

## The target fiber identification

- `leviConjugation_symm_coe` computes the inverse Levi conjugation by `g` on ambient points, and `parameterTransport_conjugate_one_apply` says that the parameter transport of the conjugate unit character is trivial.
- `targetBackEquiv z` is the explicit identity of carriers from the intrinsic reading of the dynamic target object at the conjugate unit parameter to the conjugate `(conjugationFunctor g _).obj` of the twisted representative `Az z`. It is built with `pullbackTwistThreeEquiv`.
- `targetFiberEquiv' z` is the library's target fiber identification with `targetBackEquiv` in place of the library's internal isomorphism. `targetFiberEquiv_eq` proves that it equals `targetFiberEquiv` of `RationalSemistandardWeylComparison`. The proof is `trans_transport_apply_eq` of `RationalSemistandardWeylSectionCharts`: the target is irreducible and admissible, so a fiber identification followed by product transport does not depend on the inducing equivalence.
- `targetValue` computes the values of `targetFiberEquiv' z`. They are the identity conjugates (`conjugateValue`) of the dynamic values, read through `targetBackEquiv z`. The proof combines `CoefficientFiber.fiberEquiv_eval` and `productInducedCoefficientTransport_eval`.

## The target chart

Let `c z` be the dynamic parameter `dynamicParameter m r z` of a source coordinate `z`, and `zs z` the source coordinate `(conjugateUnitaryCoordinates m m' hP K n).symm z` of a target coordinate `z`.

- `conjugateCoordinate_character` identifies the target torus character at `z` with the source torus character at `zs z`, read through `leviPullback`. It is the evaluation lemma `conjugateCharacterEquiv_eval`. `targetParameterEquiv z` is the resulting identity of carriers from the conjugate representative `conjugateRepresentative hP K n m m' π (Az (zs z))` to the target orbit representative at `z`.
- `targetDynamicPart z` is the inverse dynamic compact chart of the conjugated base object at the conjugate of `1 * c z`, followed by the twist transport `representativeTransport` along `targetTwistEquiv m d hP n π r z 1`. `targetStaticPart z` is `targetFiberEquiv' (zs z)`, then the product transport of `targetParameterEquiv z`, then the target compact restriction `parameterCompactRestriction`. `targetChart z` is their composite.
- `targetTensorMap z` is the corresponding composite on coefficient tensors. `targetTensorMap_apply` shows that it is the identity conjugation followed by the identity of carriers `pullbackThreeEquiv`, and so does not depend on `z`. The proof is the abstract identity `targetTensorChain_eq` of `SameCarrierCoefficientValues`.
- `targetInverseChart_eval`, `targetDynamic_eval` and `targetChart_eval` compute compact values. The value of `targetChart z w` at a compact point is `targetTensorMap z` applied to the compact value of `w`. These proofs use `fiberEval_compactTensorEquiv_symm`, `targetTransport_eval` of `RationalSemistandardWeylSectionTargetEval`, `targetValue`, `productInducedCoefficientTransport_eval` and `productInducedCompactEquiv_eval`.
- `targetChart_eq` concludes that `targetChart z` does not depend on `z`. Two vectors of the compact picture with the same compact values are equal (`TranslatedCoefficientValue.smoothFunctions_ext`).
