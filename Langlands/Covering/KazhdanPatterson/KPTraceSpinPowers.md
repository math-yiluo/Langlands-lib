# Scaled convolution powers of the real spin test

For a real spin cover $C$, a two-sided Haar measure $\nu$, a scale $a$ and
a cutoff $c$, `spinPower` multiplies the convolution of $n+1$ copies of
`C.test (realTarget m c)` by $a^n$. The normalization comes from the
real Abel comparison. `exists_abel_spinPower` gives a positive choice
independent of $n$ and $c$ for which the Abel transform at $2t$ equals
the linear source transform at $t$ multiplied by `detFactor t`. This is
`exists_abel_realPair_powers` with the scale brought inside the integral.

For positive rank the initial spin test is self-adjoint. In fact, for a
spin radial function supported on the positive determinant subgroup,
inversion symmetry on the diagonal lifts suffices. Apply the Cartan
factorization, cycle the outer factors together, and use the diagonal
formula and inversion symmetry of the real spin trace. On diagonal lifts
the polar spin element is one and inversion negates the log coordinates.
The target test is inversion invariant and real valued, giving the desired
self-adjointness.

For $a>0$, `spinPower_scaled` proves `IsScaledPowerFamily` with parameter
$a^{-1}$ by identifying the two convolution recursions inductively.
`spinPower_radial` preserves spin radiality and support through convolution
and multiplication by a constant. The spin coefficient identity gives
the scalar sign transformation law for every such function, and in
positive rank these functions satisfy `HasCompactSymmetry`.
