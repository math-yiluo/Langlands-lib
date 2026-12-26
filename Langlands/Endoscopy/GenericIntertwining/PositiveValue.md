# The canonical same-Levi value on a positive source line

This application of `LeviSpecialization` to AGIKMS v3, §1.8 and §§2.1–2.3, uses the choice `SameLeviFamily.normalizedValue` at the trivial twist. The assumption that a normalized value exists is essential. Under that assumption `isNormalizedValue_choice` reuses the holomorphic witness for the chosen value, since extension by zero preserves every entry tested by `IsNormalizedValue`.

For a positive step, `jacquet_meromorphic` applies continuation of the total integral to the target Jacquet functional. The positive line meets the initial region, supplying a regular point. The target Jacquet continuation acts analytically on flat sections. These facts give meromorphy for the evaluated unnormalized operator on the Jacquet domain.

`PositiveStep.normalized_value` uses this meromorphy and the punctured regularity of the positive step in `LeviPresentation.whittaker`. It then transports the operator and both functionals along the equality of the action at zero with the original inducing action. `value_operator` identifies the operator component with the normalized operator of the reindexed same-Levi family, including the correction at zero. Thus the equation is on the untwisted representation, and the normalized family is the canonical choice on the given set of same-Levi parabolics.

Inputs include a positive step and its maximal chain, both Jacquet continuations, a compatible same-Levi presentation, existence of the normalized value, an analytic correction, its scalar comparison with the inverse Arthur factor, and the local factor and transport data of the chain. Meromorphy of the total Jacquet evaluation and punctured regularity of the total integral are derived here.
