# Étale correspondence maps on intermediate reductions

Geometric inverse image is linear and preserves cokernels.
`refinedPowerInverseImageIso` therefore commutes inverse image with
the intermediate scalar-power quotients. The forward and reverse
coefficient maps on the quotients come from applying `refinedPowerMap`
and identifying the two orders of inverse image and reduction. Their
squares with the coefficient projections follow from the cokernel
comparison.

Naturality of geometric cohomological pullback in the coefficient sheaf
gives `cohomologyPullbackWithCoefficients_refinedPower`. Naturality of
the torsor trace gives `stageTrace_refinedPower`. These squares express
the compatibility of a correspondence's pullback and trace with the
quotient maps used to compare inverse limits.
