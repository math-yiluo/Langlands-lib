# Simple poles of the archimedean Gamma factors

`ReciprocalEntire.HasSimplePoles` requires a nonzero derivative of the entire denominator at every pole. Its `factor` theorem divides a denominator with a simple zero by the corresponding linear factor. The divided slope is entire by removable singularities, takes the derivative value at the center, and satisfies the factorization at every argument.

The reciprocal recurrences for `gammaReal` and `gammaComplex` follow from Mathlib's `Complex.Gammaℝ_add_two` and `Complex.Gammaℂ_add_one`, with the zero argument handled by the pole of each factor there. Differentiating a recurrence gives a nonzero derivative at zero because the denominator at the positive step is nonzero. At each successive pole the derivative is the preceding derivative times the nonzero recurrence coefficient. Induction over the poles listed in `Definitions` proves simplicity for both factors.
