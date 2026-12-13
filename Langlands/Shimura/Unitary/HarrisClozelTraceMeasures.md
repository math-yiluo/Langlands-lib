# Compatible measures for the two geometric expansions

For a subgroup of the norm-one division group, `HasDivisionGeometricMeasures` asks for a regular bi-invariant Haar measure on the subgroup and two compatible quotient measures. The orbital quotient uses ambient Haar measure. The rational quotient of the subgroup uses counting measure on the rational intersection.

## Origin and proof

`hasDivisionGeometricMeasures_twistedCentralizer` treats every rational twisted centralizer. The division datum gives a compact quotient by the discrete subgroup of principal norm-one points, which the involution preserves. The theorem `compactSpace_twistedCentralizerQuotient` gives compactness of the rational quotient of the centralizer. As in the measure construction of `Langlands.BaseChange.Unitary.SimilitudeCompactTraceExpansion`, `compactDiscreteQuotientHaarRightInvariant` makes centralizer Haar measure right invariant. Apply `compatibleMeasureExists` first to the closed centralizer in the norm-one group and then to the discrete rational intersection in the centralizer.

`divisionNormOneFibreCentralizer_eq_principal` identifies the subgroup defining the fibre measure with the twisted centralizer of the principal point by `coord_twistedConj_normOne` and `coord_divisionRationalNormOne`. Thus `hasDivisionGeometricMeasures_fibre` requires no regularity of the norm. This equality concerns only the principal point.

For a regular twisted norm equal to the coordinates of a rational unitary point, `exists_isCompatible_divisionUnitaryOrbit` transports any regular bi-invariant Haar measure on the fibre centralizer by `divisionUnitaryCentralizerEquiv`. The centralizer on the unitary side is closed, so `compatibleMeasureExists` gives an orbital quotient measure for the transported measure and unitary norm-one Haar measure.
