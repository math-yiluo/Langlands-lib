# Genuine character traces under elliptic restriction

For a locally split central extension of the general linear group by roots of unity,
`kpTrace_cover_character_ellipticCut` preserves the trace of each admissible
representation with the specified faithful coefficient character. The local field
is nonarchimedean of characteristic zero and the rank is positive. The test
vanishes off the inverse image of the regular semisimple locus and has vanishing
nonelliptic orbital integrals in the sense of `HasVanishingNonEllipticCoverOrbitalIntegrals`.
These are the two support and vanishing hypotheses on the covering test at the
second auxiliary place in `KPTraceComparisonStatement`.

At a good lift, the covering centralizer is the inverse image of the linear
centralizer. The resulting homeomorphism of left quotients transports a regular
right invariant measure to one of the same kind. The lemma `coefficientTranslate`
uses this to integrate a coefficient translate on the covering quotient by
integrating at the correspondingly translated lift on the linear quotient.

Subtract the restriction `kpTraceEllipticCut` from the test. Each coefficient
translate of the difference vanishes on elliptic orbits and agrees with the
translated original on nonelliptic orbits. Linearity of the good regular orbital
distribution therefore gives vanishing for the anti-genuine projection of the
difference. The density equivalence in `KPGeometricDensity` places this projection
in the span of conjugation differences. Admissible characters vanish on that
span and `distribution_antiGenuineProjection` identifies the result with their
value on the original difference for genuine representations.
