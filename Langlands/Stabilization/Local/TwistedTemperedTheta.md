# Ordinary compact theta on all tempered traces

Mœglin–Waldspurger, vol. 2, VIII.1.5 (1), p. 946, defines compact
theta by subtracting the lower compact terms from the ordinary map.
VIII.1.7 (1), p. 951, tests a height component by a trace.
`TwistedTemperedThetaStatement` gives a sufficient set of spectral
inputs for the ordinary Schwartz and rationality conclusions of
VIII.1.8 (1)–(2), pp. 952–953.

Use the simultaneous models of [TwistedTemperedTower](TwistedTemperedTower.md)
over a nonarchimedean local field of characteristic zero. At each level
\(l\), `temperedTraces` consists of all functionals on the compact
orbital quotient whose pullback to tests is the trace of some small
`TemperedOmega` presentation. The level need not have any strict
upper levels. The character arguments in the conclusion run through
the entire complex span of this set.

`TemperedTower.Conjugates` requires the conjugation differences to
vanish in the ambient compact quotient. For \(l<g\) it also requires
the coefficient of the weighted family on that difference to equal
the trace on the height cut of the \(l\)-term plus the weighted
coefficients of the terms at \(l<k<g\). The diagonal uses the lower
test measure. The other terms use the corresponding upper test
measures and the height coordinates of the model at \(l\).

Assume the [tempered trace and model comparison results](WeightedPadic/SpectrumComparison.md)
and the support, Paley–Wiener, weighted character and coordinate laws
of [TwistedSpectralMaps](TwistedSpectralMaps.md). There is a common
character tower covering the presentations and a represented system
of ordinary maps. The trace range at each level is exactly the set
above. For each strict inclusion the rational coefficient problem
has a unique solution and the ordinary map on compact tests is its
`rationalPhiCompact` restriction.

For the spectral conclusion identify the height image at \(l\) with
a full lattice by \(e\), with the specified `HeightChange`. Given
coroot directions \(r\), `TemperedTower.Blocks` requires each actual
weighted family pulled back along the dual coordinate map to be a
finite linear combination of the
[block characters](TwistedBlockSpectrum.md) for \(r\).
This is an additional hypothesis on the weighted characters.
Under the polynomial integration and weighted character statements
of `WeightedPadic`, the common tower then satisfies `Rational` at
\(l\). For every \(g\), both the ordinary image of a compact test
and the compact theta image of a compact orbital class have
`HasSpectrum` in these coordinates. Thus their height coefficients
are rapidly decreasing on the indicated span, with coroot-rational
spectra for each functional in it. The conclusion concerns the
ordinary maps. It leaves the endoscopic comparison and the
construction of the input spectral models separate.
