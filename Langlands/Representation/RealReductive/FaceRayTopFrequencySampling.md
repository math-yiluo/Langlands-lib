# Sampling from the frequencies of the highest neutral coefficients

`faceRayTopFrequencySampling` gives common finite sampling shifts for
any finite set of neutral exponents separated by evaluation on the ray.
It recovers a degree-\(d\) coefficient when \(d\) bounds all neutral
ray degrees and the common set contains all frequencies with a nonzero
coefficient of degree \(d\) at the point being sampled.

The proof splits the series into the specified frequencies, the other
neutral frequencies, and the negative-real-part tail. The tail has
exponential decay. After division by \(t^d\), each neutral polynomial
tends to its degree-\(d\) coefficient, and multiplication by a unit
phase preserves the vanishing errors. This leaves a finite exponential
sum of constant coefficients, to which `faceRayCoefficientExtraction`
applies with degree zero.

The normalized expansion comes from Langlands, *On the classification
of irreducible representations of real algebraic groups* (1973), §4,
equations (4.3)–(4.5) in the UBC typesetting. The proof uses the highest
neutral degree to control which frequencies need to be sampled.
