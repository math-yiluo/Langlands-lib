# A submersion criterion using dual-number points

This version of the argument of `Global.LocalModularCharacter.IdentityChart`
keeps the derivative comparison for arbitrary pointed regular families. The
regular chart at the identity comes from `exists_regularChart`. The linearized
coordinate functions on the dual-number kernel followed by the chart derivative
are injective by `injective_kernelCoordinateMap`. The chain rule in
`hasStrictFDerivAt_chart_comp` computes the derivative of a family in this
chart by exactly these coordinates on its tangent.

Applying the formula to the inverse chart gives the identity derivative, so
every member of the dual-number kernel is realized. For a family through the
identity realizing the full kernel, its derivative in chart coordinates is
therefore surjective. The strict inverse function theorem for a surjective
derivative gives equality of the image and target neighbourhood filters.
Applying the inverse chart on both sides gives the result on group points.
