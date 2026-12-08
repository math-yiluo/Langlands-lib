# The translation Jacobian in a Harris Cayley chart

`harrisCayleyCoordinateFrame` expresses the left-translated Lie algebra frame in Euclidean coordinates. Its determinant is nonzero on the chart domain. The corresponding coordinate density is the reciprocal of the absolute determinant.

`HarrisCayleyTranslationJacobianStatement` compares this density at the source and image of left multiplication where both coordinates are defined. A curve \(c(x)\exp(tX)\) differentiates in the Cayley frame. Left multiplication sends that curve to \(g c(x)\exp(tX)\), so the derivative of the coordinate translation maps the source frame to the image frame. Taking absolute determinants gives the density relation.
