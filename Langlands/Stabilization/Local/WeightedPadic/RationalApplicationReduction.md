# Reduction of the rational weighted character map to local spectral results

`RationalApplicationReductionStatement` is an internal implication. Its
conclusion is `RationalApplicationStatement` in the original universes
`u` for representations and `r` for arbitrary chamber spaces. In particular
the map takes values in `(Weighted.sourceChart M).almost.Q`, the quotient
defined by orbital evaluations.

The premises account for the two cases of the character on the Levi.

* `DescentGeometryStatement` supplies a common chamber system and trace
  orbits for an admissible Levi character. `CentralVanishingStatement`
  then transfers admissibility to the ambient group.
  `RationalWeightedCharacterStatement` and `RationalModelStatement` give
  the weighted family and the spectral input for compatible chambers.
* If the Levi character fails admissibility, `RationalChambersStatement`
  still provides Euclidean chambers. `CentralVanishingStatement` makes
  the trace span and both orbital quotients subsingletons and characterizes
  the weighted family by its vanishing. The empty family of inducing
  orbits then suffices.

In both cases `RationalPhiStatement` gives localization on the original
height groups, and `SpectrumComparisonStatement` relates its compact
restriction to the small Levi spectrum. The height coordinates and the
probability Haar measure are available from `rationalHeights` and
`Spectral.spectralMeasure`.

The central vanishing, weighted character and model premises each occur
twice. Chamber spaces in the Euclidean existence assertion lie in `Type`,
whereas the uniqueness and laws for every compatible system quantify over
spaces in `Type r`. The lattice coordinates for both assertions use
`Weighted.heightLattice n` in `Type`.
