# Spectral bounds for ordinary compact theta

Mœglin–Waldspurger, vol. 2, VIII.1.8(1)–(2), p. 952, deduces
the Schwartz property and rationality of compact theta from the
weighted characters. `TwistedThetaSpectrumStatement` carries out
this argument for the ordinary array characterized in
[TwistedSpectralMaps](TwistedSpectralMaps.md) and the common family
of trace functionals in `CharacterTower`.

Fix a level \(l\) and identify its height group with a full lattice
\(\Lambda\) by \(e\). Use a `HeightChange` for this identification.
The chart origin stays fixed. `CharacterTower.Rational` assumes
that for each \(g>l\), each common trace label and each ambient
compact test, the weighted character in these coordinates is smooth
on the imaginary torus and extends to a coroot-rational function.
The allowed rays are those of the supplied family of coroots, using
the denominator convention of [Rationality](Schwartz/Rationality.md).
The change of variables is the dual of the isomorphism from the
model lattice to \(\Lambda\). Its existence and uniqueness follow
from [SpectralChange](SpectralChange.md).

The ordinary maps must represent these weighted coefficients.
The source trace on a compact height slice uses the Levi Haar line.
The weighted character uses the ambient test Haar line. Fourier
coefficients use the negative phase and probability Haar measure as
in VIII.1.2, p. 936, and VIII.1.7, p. 951.

For every ambient level \(g\), the ordinary image of each test
and the compact theta image of each orbital class have rapidly
decreasing coefficients and a coroot-rational spectral function
in the reindexed chart. The conclusion holds on the complex span of
the common traces. Application to all tempered characters requires
that their traces belong to this span. The recursion is VIII.1.5(1),
p. 946, with compact maps on tests and theta on orbital classes.
