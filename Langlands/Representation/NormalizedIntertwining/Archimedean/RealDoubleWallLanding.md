# Moving the second discrete Fourier condition to the middle pair

`Wall.realDoubleWallLanding` proves `Wall.RealDoubleWallLanding`. Start on the
standard module induced from two real discrete blocks `d,e` of rank two. Take
three successive block Jacquet functionals at positions 0, 1 and 2, applying
Frobenius reciprocity after each. `RotationData` records the Jacquet equations
for one such multiplier. Write $w$ for the absolute weight of `e`.

Suppose that after the first multiplier the last two normalized exponents are
$e_{\rm exp}+w/2,e_{\rm exp}-w/2$ and that the last three sign parities are
$1,(w+1)\bmod 2,0$. The next multiplier satisfies the recurrence at $2-w$
on parity $w\bmod 2$ with reflection sign $(-1)^w$, and the last satisfies
the recurrence at 2 on odd indices with reflection sign $-1$. Then the final
function has zero Fourier coefficients at position 1 for every integral
mode $|j|<w$ and every compact argument.

This is a specialization of the Fourier transport in `RealSwapLandingInStages`
for the length-two real segment calculation in exterior translation. First,
`keep_second` identifies the characters after the rotation at 0 and uses
`blockFourierCoefficient_frobFun_eq_zero` on the disjoint pair at 2. The compact
criterion for the standard module therefore retains the induced block `e`.
The second part of `realSwapLandingInStages` applies to the two remaining
rotations, after matching their parities. The Fourier identities required
there follow from `blockFourierCoefficient_frobFun`.
