# Central averages of archimedean radial powers

Let the cover have positive degree $n$ and positive rank. Fix a global character pair satisfying `IsKPCompatibleCentralCharacter`. Assume the ordinary character is trivial on the image of `PositiveRealIdeles.full`.

At a complex place $v$, write $s_v$ for the cocycle section. The local restrictions of the two characters satisfy

$$
\Omega_v(\iota(b)s_v(aI)^n)=\varepsilon(b)\chi_v(aI)
$$

for every coefficient $b$ and every local unit $a\in K_v^\times$. Here $\iota$ denotes the coefficient inclusion. To see this, `complex_scalarPower` computes the adelic scalar power using the local lift $s_v(aI)$. The correcting Hilbert symbol is trivial at a complex place. The coefficient condition and the scalar condition in the global compatibility hypothesis now give `complex_centrePower_character`, using `kpTrace_linear_restriction` to compute the ordinary restriction.

Over a totally complex field, `HasArchCentreMeasures` requires `IsCentreMeasurePair` at every infinite place. Given two families of central Haar measures, `exists_archCentreMeasures` chooses new covered measures at infinity according to `exists_centreMeasurePair`, keeping every ordinary measure and every finite covered measure fixed.

For such a pair of measures and the characters above, `HasArchPowerFactors.averagedMatch` gives `HasOrbitalInfiniteStarMatching` for the full central averages of the radial convolution powers. At every infinite place, `IsCentreMeasurePair.powers_match` applies by the character identity. The sign family can be taken trivial by `kpTraceInfiniteMatch.of_trivial_sign`. The conclusion concerns orbital integrals on rational elements with regular elliptic $n$th power. No finite matching condition is used here.
