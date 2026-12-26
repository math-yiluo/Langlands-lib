# Weights of the real elliptic torus

Consider the real norm-one torus in T. Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75. The character
parametrization here follows from Fourier analysis in the coordinates of
`RealCircle`.

For nonsquare real $d$, `realWeight d n` raises the circle coordinate to
$n(())$. Using an index $n : \mathrm{Unit}\to\mathbb Z$ lets us apply the
finite torus Fourier formulas directly. Negation of the index takes the
character to its inverse. `torusFourierCoeff_realTorusCircle` identifies
the Fourier coefficient of the transported function for the pushforward
measure with the original integral against `realWeight d n`. Both formulas
multiply by the character itself and retain the given measure.

`realWeight_injective` uses orthogonality. If two characters agree, the
character of the difference is identically one, so its integral against
Haar measure is nonzero. `realWeight_surjective` applies Fourier uniqueness
to the inverse of a continuous character. If the character were missing
from the list, every Fourier coefficient of the inverse would vanish by
`characterIntegral_one`. The inverse would then vanish everywhere, which
is impossible for a unit-valued function.
