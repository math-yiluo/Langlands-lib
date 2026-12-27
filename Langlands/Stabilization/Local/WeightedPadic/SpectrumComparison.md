# The compact map in a small Levi spectrum

`Weighted.LeviSpectrum` uses small types for the representation index,
the inducing families and the vector space of classes. In contrast,
`TemperedOmega M` ranges over all presentations of the smooth space of a
finite-length tempered twisted representation in a chosen universe.
Even when the spaces themselves are small, this collection can live in
a larger universe.

`smallSpectrum` takes a rational `SourceLevi`, a Levi `Weighted.SpectralFrame`
and a `TemperedModel` indexed by all these presentations. The class space
\(V\), the inducing index and the spaces for the inducing lattices must
already be small. The construction uses the image of
\(\mathrm{rep}:\operatorname{TemperedOmega}(M)\to V\) as its new
representation index and the inclusion as its new class map. It keeps
the twists, orbit maps, vanishing sets and both linear transforms. The span
condition holds because each generator in the original presentation is
still present. Thus no choice of a preferred realization of each class
is needed.

`SpectrumComparisonStatement` specializes `RationalPhiStatement` to
standard lattice coordinates on the Levi and ambient group. It retains
the hypotheses of full lattices, a dual pullback, `SpectralInput` and
ambient equivariance on the translated chart. Both frames include Haar
probabilities. The Levi one is used in the coefficients.

The statement gives `Weighted.LeviSpectrum.Conditions` for the resulting
spectrum \(Q\), unique existence of the map on almost compact tests, and
the equivalence
\[
 Q.\mathrm{Matches}(f,q)
 \quad\Longleftrightarrow\quad
 q=\mathrm{rationalPhiCompact}(f).
\]
In particular any `Q.phi` obtained from its defining existence condition
is the same map. The reason is that the regularity, finiteness,
Paley–Wiener and descent hypotheses refer to the unchanged class model.
Trace support follows from `HeightSupportStatement` and the identification
on representatives, and weighted support uses the affine projection in
`RationalPhiStatement`. Testing coefficient equality on the image of
the class map is equivalent to testing it on all representations.
`Spectral.HeightCutoffStatement` identifies the trace coefficient of the
component with the trace of the corresponding slice. Existence follows
from the compact formula, and separation on each component forces equality
of the almost compact classes. This comparison concerns the same orbital
quotient on both sides.
