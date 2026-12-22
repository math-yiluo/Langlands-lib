# Spectrum of the stable and first endoscopic maps

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.2.4 (p. 960) and VIII.3.1(4) (p. 962), apply the Schwartz and rationality
assertions of VIII.1.8 to stable subtraction and then to the first endoscopic
maps. `EndoscopicSpectrum.EndoscopicSpectrumStatement` is this implication
in the orbital coordinates of `OrbitalChart`. It takes `Schwartz.FourierSeriesStatement`
from VIII.1.7 as an explicit premise for summability.

`Good` requires rapid decay of one coefficient sequence and a coroot-rational
extension of its Fourier series. The lattice is written in coordinates based at
an origin of the affine height space. `HasSpectrum` requires these properties
for a family of linear forms on compact classes. It uses `Schwartz.IsSchwartzClass`
and `Schwartz.HasRationalSpectrum` with the indicated lattice and coroot rays.
In the stable application these forms are the stable tempered characters.

`LinearStatement` gives submodules of good sequences and classes on a full
lattice. It also allows the family of forms to be enlarged to its complex span,
as in the reduction to elliptic and induced characters in VIII.3.6 (p. 965).
The denominators of distinct summands need not coincide.

`FirstStatement` assumes the spectral assertions for the ordinary maps after
projection to the fixed target. It uses one collection of allowed rays throughout,
so in applying it one includes the rays for the smaller groups in those of the
ambient group. The conclusion covers `StableSystem.subtract`, its evaluation on
chosen stable lifts, the principal formula with the identity term replaced, and
`EndoscopicFamily.theta` for a fixed elliptic datum. Descent to stable classes
independently of the lifts is the separate kernel criterion of `StableTheta`.
The passage from the first maps to a simultaneous inverse transfer, where the
lattices can differ, is outside this assertion.
