# Character factor poles in a real discrete-series crossing

`RealCharacterFactorPole` tests a real Gamma factor at the difference of two
character exponents with their pair parity added.
`RealInducedPairCharacterPole` is the disjunction of those tests for the four
character crossings of `RealInducedSwapGeneric`.

For positive weights `p` and `q` and a complex exponent difference with
nonnegative real part, a pole forces the first crossing difference to be
`−m` for a natural number `m` with `2m ≤ p+q`. The remaining differences are
`p−m`, `q−m`, and `p+q−m`. The first crossing has a pole only when `m` has
parity `q+1`. A middle crossing has a pole only when `m` has parity `q`
and reaches one of the weights. The last difference has positive real part.

`exists_real_inducedPair_cancellation_of_characterPole` uses the choices
from `RealInducedSwapIntegralNormalization`. When `m` is between the
weights, the proved interval bounds give at most one removed multiplier
denominator and the required finite-mode cancellation. When `m` is below
both weights, only the first crossing contributes a potential denominator
and the middle crossing with difference `q−m` has finite Fourier support.
Its cutoff fits the second block's weight. These are the cancellation
conditions of `RealInducedSwapRegularization`.
