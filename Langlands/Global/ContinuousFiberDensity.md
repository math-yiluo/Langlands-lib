# Continuous families of measures on level sets

`HasContinuousFiberDensity` specifies measures concentrated on each fiber of a map. For each continuous compactly supported weight on the source, integration on the fibers gives a continuous density for the weighted image measure, tested against continuous functions.

`continuous_fiber_integral` proves joint continuity when the test varies with an additional parameter. Suppose each measure is finite on compact sets. A continuous compactly supported majorant equal to one on the projection of the closed support bounds the relevant masses locally, by continuity for fixed tests. Compactness gives uniform control of the variation in the test on that projection. The triangle inequality and continuity for the fixed test at the base parameter finish the estimate.

`compact_support_fiber_integral` bounds the support of the resulting function by the image of the original closed support under the product of the identity and the level map. For a continuous level map this image is compact. `HasContinuousFiberDensity.integral_prod` then applies Fubini to both integrals and uses the density identity separately for each parameter.
