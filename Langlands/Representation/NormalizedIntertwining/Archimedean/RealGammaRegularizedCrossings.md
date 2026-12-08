# Entire Gamma-regularized real crossings

`realGammaRegularizedMultiplier` multiplies each generic Fourier multiplier by the reciprocal real Gamma factor at the unit-shifted argument. At a multiplier denominator root, it uses the erased-denominator multiplier and the divided slope of the reciprocal Gamma factor. The corresponding Gamma zero follows from the pole set. In a neighborhood of each argument the divided product is analytic and agrees with the generic expression off the isolated roots. Reflection symmetry is inherited from the multiplier.

The regularized multiplier is recurrent at the shifted parameter because its scalar Gamma factor is constant across the modes. At a positive numerator root it has the finite cutoff of the generic formula. These properties also give the two recurrent crossings for a character and an induced block.

`RealInducedPairGammaMap.entireMap` composes four Frobenius maps using these symbols and restricts to the two inducing blocks. Analyticity follows on compact degree layers from the analyticity of each Fourier mode. At generic arguments, replacing each symbol by the scalar Gamma factor times the corresponding generic multiplier gives the product `realInducedPairReciprocalGamma d e 1 z` times the shifted generic composite.
