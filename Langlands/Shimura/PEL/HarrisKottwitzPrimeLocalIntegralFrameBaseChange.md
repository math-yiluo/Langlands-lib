# Base change of integral lifts of full Harris level

`awayFrameBaseChangeEquiv` uses the inverse of the actual rational Tate comparison and the identity on the twist. The geometric point and its composite have the same section ring, and the pairing calculation is `awayWeil_pullback`. The forward map is `AwayFrame.pullbackOver`.

`AwayFrame.isIntegral_pullbackOver_iff` compares the image of the reference lattice and the rational image of the actual integral Tate module through these equivalences. The same integral twist basis works at both points. For `AwayFrame.liftsFullLevel_pullbackOver_iff`, injectivity of the integral-to-rational map gives the base-change formula for the maps from the reference lattice. Evaluating at the level modulus compares the reductions, and `fibreTuple_pullback` gives the same comparison on the ordered marking. This is the base-change compatibility of the integral lift condition used in the ordinary full-level comparison in Lan's thesis, §1.4.3.

Declarations that involve the reference lattice take an arbitrary `ReferenceLattice` instance on the datum (module `HarrisKottwitzPrimeLocalReferenceLattice`), and the reference lattice is the lattice of that instance. When no other instance is supplied, it is `defaultReferenceLattice`.
