# Evaluation in frames on a composite pullback cover

An equivariant cover isomorphism induces a contravariant isomorphism of
associated sheaves. `inverseImageAssociatedSectionEvaluation_coverIso`
evaluates the induced inverse-image map by sending the frame to the original
cover. It uses naturality of the inverse-image comparison for cross-cover maps
and section evaluation of the resulting cross-cover map.

`associatedInverseImageProjectionComparison` composes the inverse image
comparison for a commuting triangle with the associated-sheaf comparison
on its intermediate base. In `inverseImageAssociatedSectionEvaluation_compositeCover`,
the associated-sheaf pullback formula for a composite identifies the resulting
map with the inverse change of cover after the single pullback. The inverse
change sends the projected frame back to its original lift.
