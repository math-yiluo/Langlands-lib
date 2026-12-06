# Restriction and splitting of the Harris operator trace

A test whose restriction to the norm-one group vanishes off the multiplier-one subgroup can be integrated over that subgroup. The subgroup is open, and its inclusion is a measurable embedding. `integrable_integral_multiplierOne` gives integrability and equality of the integrals for a supported integrand after pulling back the measure. If the original measure is Haar, its pullback is Haar by `isHaarMeasure_comap_harrisMultiplierOneInclusion`.

For a complete Hilbert subspace and its orthogonal complement, the trace-class integrated operator has trace equal to the sum of its diagonal-block traces. Orthogonal compression commutes with the vectorwise integral. Applying these facts to `RealRepresentation.HasTrace` gives `harrisMultiplierOneTraceSplit`, with each compressed trace taken against the pullback of the supplied measure. On an invariant Hilbert subspace the compressed action is the restricted action.
