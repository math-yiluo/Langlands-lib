# Weighted Hilbert realization on a finite central covering

`CoverHilbertSpace` is complex \(L^2\) for the weighted measure on the lifted rational quotient. `coverHilbertPullback` is the linear isometry onto its image in the weighted ambient \(L^2\) space and agrees almost everywhere with composition by the covering group's rational quotient map. It uses the measure-preserving map for the weighted measures in `CentralCoverWeightedSiegelMeasure`.

`CoverWeightedHilbertRealizationStatement` gives linear measurable representatives of the quotient classes and pulls them back to pointwise left-invariant functions for the rational splitting. `coverWeightedHilbertRealization` obtains the linear section from `L2MeasurableRealization` and uses the pushforward identity for the square integral. Given domination of the enlarged quotient measure by \(C\) times the original measure, the enlarged square integral is finite and its square root is bounded by \(\sqrt C\) times the original Hilbert norm.

This is the covering realization of the weighted Hilbert space in Bernstein–Lapid, §7.4, p. 215, for use in the smoothing estimate of Lemma (2), p. 216. The norm uses the weighted frame measure on the inverse image of the parabolic fundamental domain.
