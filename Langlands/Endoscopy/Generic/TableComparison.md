# Local comparison at a classical split

`Langlands.Endoscopy.Generic.TableComparisonStatement` is a step in the
nonarchimedean argument of AGIKMS, Corollary D.1.3 (pp. 180–181), using
Remark 1.6.2(3) (pp. 22–23) and Appendix D.3 (pp. 182–187). It gives the
`Comparison` input of `ClassicalStepStatement` from the following local
data `TableGerms` at a split. The split and its induced embedding are fixed
throughout. No endoscopic character identity is used here.

* For the original group at the datum in question, and for the two factors
  at their base data, a `TableChart` places the parameter in the image of
  the same `PacketTable`. It identifies the group topologically with the
  identity component and identifies its right invariant Haar measure with
  the restriction of the table measure. It requires surjectivity of the
  full packet pairing, an involution and `FibreRestriction` for each fibre.
  The latter includes the branching and determinant partner conditions in
  the even orthogonal case.
* For coordinates realizing these three charts there are `SplitGerms`.
  Realizing a chart means using the given identification and involution
  and extending the transported tests by zero. The assertion is quantified
  over such coordinates so the local data need no particular proof of the
  restriction formula. Their existence as `Coordinates`, including that
  formula, follows from `TableCoordinatesStatement`.
* The source character family is the connected packet. The target family
  consists of external tensor products, with the product Haar measure and
  pairs of Whittaker data indexed by the target regular orbits. The input
  `GermComparison` uses matching after the three independent averages and
  zero extensions. Its hypotheses include the local expansions, orbital
  and lattice conditions, multiplicity bounds, transfer and the normalized
  sign conditions of `GermTest`. In addition the source involution and the
  two separate actions on the product must satisfy `GermModel.Symmetry`.

The conclusion gives a regular test and a realization by connected
spectral tests, including a finite tensor expansion on the product. Using
an identity on matching sums of tensors is a separate step. This result
does not assert that these local data exist for every table entry.
