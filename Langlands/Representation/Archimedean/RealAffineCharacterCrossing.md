# Regularized affine crossings of real character blocks

Give each real standard block a complex slope, so that its exponent shifts by
the slope times the parameter \(z\). For two adjacent character blocks \(a,b\)
with slopes \(s,t\), the difference of the shifted position exponents is
\[
  a.\mathrm{exponent}-b.\mathrm{exponent}+(s-t)z.
\]
The crossing keeps the spectator blocks and their slopes in place. It swaps
both the characters and their attached slopes.

`crossing` is the Frobenius map of the regularized symbol from
`RealRegularizedCrossingSymbols` on the fixed compact models. It commutes with
the right orthogonal action at every parameter.
`RealAffineCharacterCrossingStatement` says that if \(s\ne t\), it intertwines
the two affine Lie actions throughout one neighborhood of zero, uniformly in
the real matrix direction and the input vector. The proof supplies the same
symbol on the shifted models, applies the shifted recurrence using the
position-exponent difference above, and transports back by `RealAffineCompactFamily`.

`eventually_crossing_comp_opposite` computes the composition with the reverse
crossing as \(z^k\) times the identity on the source. Here \(k\) is the sum of
the two oriented denominator-removal orders. On the parity class the Fourier
coefficient identity follows from the generic reciprocal relation away from
zero and the regularized scalar product at zero. The other coefficients of the
source vanish by parity. Reversing the two marked characters gives the formula
on the target, with the same exponent by `crossingOrder_comm`.
