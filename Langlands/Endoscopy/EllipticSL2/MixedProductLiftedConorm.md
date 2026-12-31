# Fixed global tests and lifted orbital products

Use `Mixed.Lifts` with its projection conditions, finite transfer
normalizations `N` with compatible quotients `O`, the signed real orbital
measures `A` at central tuples `z`, and the real scales and measures of
`MixedProductLiftedExpansion`. Assume the selected local radicands are
nonsquare and the real group measures are Borel Haar. The real orbital
row `R` must satisfy `RealFormula` for the chosen lifts.

`Calibrated` allows independent regular source and target masses. After
multiplying both by the regular weights, it compares their sums on each
global half-trace. It also requires `TraceCalibration` for the signed
source coefficients against the target coefficients multiplied by the
central lift weights. Thus the comparison uses sums on each tuple of
finite traces for each central index and sign pattern. With a nonempty
family of real places, Haar real torus measures and injective `z`,
`calibrated_iff` proves this is equivalent to equality on all pure source
tests of the source expansion and the lifted target expansion after
transfer. The proof descends both expansions, cancels the transport
equivalence and uses `orbitalExpansion_eq_transfer_iff`.

`Decomposes` requires that, for each linked pair and each endoscopic orbital
datum, one calibrated choice of masses express the orbital integrals of
**all** corresponding translates of fixed global tests `f` and `g` by the
specified finite combinations `P` and `Q`. This decomposition is an input.
`decomposes_iff` identifies it with `Mixed.Conorms` after descent of the
target tests. In one direction `orbitalExpansion_eq_of_trace` permits
replacing the source masses by the target regular mass and the exactly
calibrated singular masses in ordinary coordinates. The converse uses
inverse regular weights and surjectivity of `centralMass`. This argument
needs only sufficiency of the trace conditions, so it allows repeated
central tuples.

Assume in addition a globally nonsquare radicand, a nonempty real index
set, an open finite-coordinate window, and lifted regular agreement of
`P l` and `Q l` at every translate `l`. Then `matchesTranslates` descends
regular agreement and applies `Mixed.Conorms.matchesTranslates` to the same
`f` and `g`. This includes singular conorms. With the inputs, group and
automorphism hypotheses, measures and test conditions of `OrbitalAverage.averaged`,
`averagedMatching` deduces the corresponding averaged identity.
