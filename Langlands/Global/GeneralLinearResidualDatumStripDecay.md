# Strip decay after insertion of the Laplace weight

`HasIntervalCentreStripGrowth` bounds a scalar function on the strip by $B(1+\|v\|)^N$ for one nonnegative constant and one natural exponent. Here $v$ is the full imaginary point in the orthogonal line coordinates, including the transverse variable.

For any chart matching the datum ranks, `DatumGramContour.laplaceWeight_strip` proves rapid decay of the product of profile transforms. It uses `injective_planeFrequency` and `laplace_strip_decay` on the source factor. On the conjugated target profile `laplace_frequency_decay` with exponent zero gives a uniform bound.

`stripDecay_laplaceWeight_mul` uses exponent $N+p$ in this estimate with $p$ one more than the real dimension of the imaginary centre space. Multiplication by the polynomially bounded coefficient leaves decay of order $p$, as required in `HasIntervalCentreStripDecay`. `laplaceWeight_mul_strip` combines this with joint measurability and holomorphy along almost every line, using `differentiable_laplaceWeight` and the continuous line parametrization. The growth, measurability and slice holomorphy hypotheses concern the remaining coefficient after clearing the prescribed pole factors. The result does not establish them for intertwining operators.
