# Proof of the spectral properties at a fixed elliptic datum

`EndoscopicSpectrum.endoscopicSpectrum` proves `EndoscopicSpectrumStatement`:
from `Schwartz.FourierSeriesStatement` it derives `LinearStatement` (the
theorem `linear`) and then `FirstStatement` (the theorem `first`).

For two rational extensions clear the concatenated lists of poles. The two
numerators are multiplied by the opposite denominators, which are regular by
induction on the lists. The union of the two lists introduces no new rays.
The triangle inequality adds the rapid decay bounds. `spectralMeasure` supplies
a normalized Haar measure, so the Fourier premise gives summability and permits
termwise addition. Scalar multiplication follows directly. This constructs
the submodule `sequences`.

For each character, taking the coefficients of an almost compact orbital
class is linear. Intersect the inverse images of `sequences` under these maps.
For a fixed class the coefficient map on linear forms is also linear, so its
inverse image contains the span of the prescribed character family.

Induct on the dimension in the stable recursion. By `StableSystem.subtract_apply`
each subtraction lies in the submodule if the initial map and all subtractions
at smaller groups do. Evaluate at the chosen lifts to get the stable terms.
`EndoscopicFamily.theta_apply` gives a finite linear combination, and
`EndoscopicFamily.principal_eq` identifies the exceptional formula with the
initial map. This implements the two linearity arguments of VIII.2.4 and
VIII.3.1(4) in Mœglin–Waldspurger, vol. 2, pp. 960 and 962.
