# Rational chambers and the upper comparison

`RationalChambers.upperFromWalls` is a derived criterion for the upper paths of AGIKMS, Theorem 6.5.1. Its conclusions are a comparison for the reordering at the marked exponents and the four normalized products at imaginary parameters off one exceptional zero set. The hypotheses refer to individual chambers, local wall entries and the scalar and mass comparisons on the original diagram. They do not require choosing a common meromorphic family.

## Geometry

`FlagCompact.StandardModel` identifies the parabolic, Levi and radical with the rational point subgroups of one root presentation. `StandardModel.geometry` uses closedness of the parabolic and continuity of the projection for this presentation. Contraction by the split component cocharacter places each compact set in the radical inside a compact open subgroup.

`RationalChambers` combines such models for the standard parabolics with a rational system for the fixed Levi, finiteness, chamber distance and compatibility of measures. `products` supplies the projection conditions for `ProductGeometry`. The height data in `height` use the Iwasawa decomposition for each presented chamber and the triviality of the defining norm characters on the compact intersection after projection.

## Normalization

The proof constructs `arthurRationalSource` using the mass tests, scalar tests, compact lift, nontrivial entire scalar and detection of the nonzero restricted coroots. It applies `WallTests.adjacent` to this family, using the height data and the flat extensions on the rational chambers. The local hypotheses include an invariant positive form, reflected block pairs, opposite wall weights, split-central weights, central walls in more than one coordinate, and independent integral and scalar tests on the adjacent pairs. `CommonSource.upperOfAdjacent` then gives both conclusions.

This deduction assumes the unramified product criterion and the p-adic central wall, adjacent regularity and adjacent axis statements. It does not evaluate the wall integrals or the normalization scalar.
