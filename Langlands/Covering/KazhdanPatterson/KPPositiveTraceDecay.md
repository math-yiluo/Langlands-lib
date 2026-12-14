# Strict spectral bounds from positive sums of power traces

`KPPositiveTraceDecayStatement` is the finite-dimensional part of the exponent argument in Flicker–Kazhdan, *Metaplectic correspondence*, §21. For finitely many complex endomorphisms on possibly different finite-dimensional spaces, suppose a linear combination of their power traces with strictly positive real coefficients tends to zero as the exponent tends to infinity. Then every eigenvalue of every endomorphism has norm strictly below one.

`kpPositiveTraceDecay` writes the traces as power sums over the union of the characteristic roots. Each eigenvalue contributes a strictly positive weighted sum of its multiplicities. In `kpStrictOfPowerSum`, subtracting a scalar multiple of the sequence from its shift removes one unwanted base and preserves decay. Iterating leaves a nonzero multiple of the selected geometric sequence. The spectral bound follows from the criterion for convergence of a geometric sequence to zero.
