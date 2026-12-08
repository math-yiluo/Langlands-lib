# Analyticity of the normalized four-character formula

`realInducedPairCoarseGammaRatio` is a polynomial obtained by applying the complex reciprocal Gamma recurrence to the two factors in the size-two block pair. Its product with the shifted denominator is the original denominator. At a double character pole in the closed half-plane the exponents and absolute weights agree, so at least one of the coarse arguments vanishes at the center.

The shifted reciprocal real Gamma product supplies exactly the parameter powers introduced by removing denominators in the four generic multipliers. At an unshifted character pole, `RealInducedPairScalarPoles` gives a choice whose regularized composite vanishes on the actual source. The finite-layer simple quotient removes one linear factor. At a double pole the coarse Gamma polynomial supplies the second linear factor. The remaining scalar denominator is analytic and nonzero at the center.

`real_inducedPair_normalized_fourCrossings_analytic` constructs a weakly analytic extension of this normalized formula, with a finite-dimensional range for each fixed input. It establishes equality to the shifted generic composite multiplied by the Gamma expressions at punctured parameters near the center. The scalar Haar and epsilon factors and transport to presentations of the integral are separate from this formula.
