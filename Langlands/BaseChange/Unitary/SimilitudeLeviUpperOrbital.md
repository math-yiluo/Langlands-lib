# Twisted orbital measures for leading blocks

`OrbitalMeasuresAt.EtaleOrbit` specializes orbital measures to a general linear group over an unramified étale algebra with entrywise twisting and integral-level Haar. It is the upper analogue of `FieldOrbit` in `SimilitudeLeviLinearOrbital`.

For a fixed regular semisimple field element $x$, take an upper element $\delta$ and a conjugator $z$ with $z^{-1}N(\delta)z=x$ after scalar extension. `exists_etaleOrbit` uses `normAssociatedCentralizerEquiv` to transport the chosen centralizer Haar at $x$ by extension and conjugation by $z$. The helper `exists_of_equiv` supplies a compatible quotient measure by `compatibleMeasureExists`, using two-sided invariance of both Haar measures. The resulting measures work simultaneously for all concordant Schwartz–Bruhat pairs by `twistedMatchingVia_of_areConcordant`.

`exists_upperLeadingOrbit` applies this construction in the coefficient coordinates of a similitude datum. For each upper double coset it uses `areConcordant_transferredLeadingTest` and the Schwartz–Bruhat realization of the transferred test. The twisted orbit function is integrable and its integral is the field functional `sphericalOrbital` evaluated on that test.
