# The two normalized extensions in the absolute multiplier

`CommonTwists.Refined.FullTorus.normalizedMultiplier` forms the multiplier of the matched pinning with the extensions normalized on the actual hyperspecial cosets. It uses the original endoscopic argument and the source at the initial point of the twist. The `FullTorus` construction does not require the two auxiliary origins used to present the group factor in `LeviData`.

On the source, `DiagramLeviModel.sourceExtension` takes the intersection of the ambient hyperspecial subgroup with the Levi. Its coset is the inverse image of the ambient twisted hyperspecial coset, by compatibility of the inclusion with left translation and the equality of origins. `sourceLift_eq_iff` detects agreement of an equivariant lift with this function by testing one element of that coset.

For `SourceParameter.value_initial`, the torsion coordinate belongs to this coset. The exponential translating it has trivial character by `SourceParameter.initial_trivial`. On the target, `DiagramLevi.TargetChart.value_original` compares the given lift at the original argument and the integral origin via `TargetChart.original`. Writing the first point as a translation of the second and cancelling the common lift value shows that the translating character is trivial. This proves that the extension of `CommonTargetExtension` takes value one at the original argument.

`normalizedMultiplier_eq` uses the ambient twisted Levi model and the root norm condition to obtain both group bounds by `DiagramReference.bounds_of_norms`. It applies the matched pinning multiplier identity and the two evaluations above. Under the indicated level, source parameter, target cover, regular fibre and integral representative hypotheses, the result is exactly the relative constant. This identity leaves the evaluation of the relative constant separate.

Finally `LeviData.κ_eq_normalizedMultiplier` identifies the scalar in the comparison of group and Lie factors when the two supplied lifts are the normalized functions. The auxiliary origins in that comparison need only satisfy their original value conditions.
