# Associated regular centralizers of the chart products

`SimilitudeChartDatum.chartAssociatedCentralizerMeasures` proves
`ChartAssociatedCentralizerMeasures D c γ δ` for a regular element `γ` of the
ordinary chart and an element `δ` of the extension chart in its ambient norm
fiber. The chart datum has a finite nonempty factor set and nonzero rank. The
construction works for both multiplier constraints.

`associatedCentralizerEquiv` identifies each product centralizer with the
product of its relative centralizers and applies `twistedCentralizerConj`
factor by factor. The resulting continuous group isomorphism sends the
multiplier of an ordinary centralizer element to its scalar extension.
`extendScalars_mem_Cₑ_iff` reflects the chart constraint under scalar extension.
In the common-multiplier case, a common extension scalar with fixed coordinates
descends to a common base scalar. These facts identify the two multiplier
images, their chart intersections, and the chart centralizers themselves.

`chartUnitSet` is the subset of the quotient of an ambient centralizer by its
chart intersection whose multiplier classes meet the image of the level.
`ChartOrbitalDisintegration.chartUnitSet_spec` proves that this set has
quotient mass one. Its image under the intersection transport is the level
subgroup of the scalar image, which has mass one by `imageUnit_volume`.
`exists_Kₑ_extendScalars_iff` proves that the centralizer transport matches the
two unit sets. The ordinary and extension level multiplier images consist of
multipliers of order zero. For common multipliers, an extension scalar whose
Frobenius coboundary has order zero is a base scalar times a scalar of order
zero. This gives the descent of the level condition modulo the chart constraint.

Given a chart orbital disintegration on each side, assume the centralizer
isomorphism carries the ambient centralizer Haar measures to one another.
`measurePreserving_subgroupContinuousMulEquiv_of_isCompatible` pushes forward
the compatible pair of chart centralizer and intersection quotient measures.
Uniqueness of Haar measure gives a scalar relating the transported chart
centralizer Haar measure to the specified one. Compatibility makes the same
scalar relate the quotient measures in the opposite direction. Evaluating at
the matched sets of mass one shows that the scalar is one.

The multiplier comparison is derived from the description of the products of
unitary similitude groups in R. E. Kottwitz, *Base change for unit elements of
Hecke algebras*, Compositio Math. 60 (1986), §4, pp. 249–250, and L. Clozel,
*The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), §6.1,
pp. 282–285. The proof uses the Library's compatible quotient measures to
express the Haar normalization.
