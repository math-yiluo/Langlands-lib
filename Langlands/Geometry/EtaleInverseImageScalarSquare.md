# Scalar extension and commuting inverse-image squares

The scalar-extension comparison for geometric inverse image
commutes with `inverseImageSquare`. Composing the two paths with
the isomorphism to a composite inverse image reduces the equation
to compatibility of scalar extension with composition and with
transport along equal scheme maps.

`projectedCorrespondenceCoefficient` uses these canonical
comparisons to project a map between the pullbacks along the
two legs of a correspondence. At each stage it first identifies
the pullback of the projected source with the projection of
the original pullback. It then applies the projected coefficient
map and the inverse comparison for the target.
