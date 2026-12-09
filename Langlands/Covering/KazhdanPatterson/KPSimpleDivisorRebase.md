# Reduction of the simple-root identity to the Euler-normalized integral

`KPSimpleDivisorEulerIntegralStatement` expresses the integral calculation for a flat section whose base inducing character is trivial on the power coroot of the chosen simple root. Along the line with coordinates \(-kz/n\), the integral multiplied by \(\Lambda(1+z)/\Lambda(z)\) agrees, in the convergence region and in cross-multiplied form, with a holomorphic function on the right half-plane. Its limit through positive real parameters is the inducing section value divided by the additive covolume of the integer lattice for real and twice complex Lebesgue measure.

`kpSimpleDivisorRebase` derives the normalized identity on the divisor from this integral calculation. It absorbs the original divisor parameter into the inducing character and real exponent, and uses the section at that parameter as the base of a new flat family. The equality between the canonical power coroot and the element evaluating the root Hecke character shows that the new simple-root character is trivial. Applying `kpSimpleDivisorContinuation` with the trivial Hecke functional equation then multiplies the integral limit by the same nonzero covolume, giving the original section value.

This reduction uses Kazhdan and Patterson, *Metaplectic forms*, § I.6, and the trivial Hecke functional equation in Tate's normalization.
