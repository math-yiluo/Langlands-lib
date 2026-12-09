# Evaluation of reverse transport in an étale frame

This module derives two identities from `EtaleTransportDatum.reverseMap`.
The comparison from the restricted source associated sheaf to the common
cover is an isomorphism by the finite geometric torsor hypothesis. Composing
reverse transport with this comparison cancels its inverse and gives the
cross-cover map for the reverse coefficient morphism.

For a chart with a lift to the common cover, evaluate this identity along
that lift. The definition `restrictedAssociatedSectionEvaluation` composes
the restriction comparison with evaluation in a lift into the base-changed
cover. The source comparison uses this evaluation along the induced source
lift with the identity coefficient morphism. The
cross-cover map from the target evaluates along the induced target lift and
then applies the constant sheaf map of the reverse coefficient morphism.
Both evaluations use `etaleCrossCoverMap_sectionEvaluation`.
The restriction evaluation also agrees with evaluation in the original
cover at the projected lift, followed by the comparison on constants.
