# Essential square-integrability from the segment Jacquet formulas

`kpSegmentHead_essentiallySquareIntegrable_of_segmentFormulas` holds for
any cocycle family. Its inputs are block comparisons, ascending inducing
tensors and the constituent formulas for all segments, and the vanishing
and terminal-first Jacquet formulas of the given segment. From these it
proves that every head of the segment is essentially square-integrable
modulo the actual centre, for every Haar measure on the centre quotient.

The constituent formulas give a socle at the character of the head. A
maximal cut not divisible by the rank has zero Jacquet module. At a block
boundary, the terminal and initial intervals have heads by the inducing
tensors and the head formula. The terminal-first Jacquet formula gives
their metaplectic tensor, and `IsKPSegmentHead.hasStrictUnitaryKPJacquetSpectra_of_orderedCuts`
turns these into strict normalized Jacquet tests. The covered sufficiency
criterion then applies through
`IsKPSegmentHead.essentiallySquareIntegrableModuloCenter_of_maximalJacquet`.
This is the final clause of Kaplan, Lapid and Zou, Proposition 7.2.

`kpSegmentEssentialSquareIntegrability_of_formulas` specializes to the
Kazhdan–Patterson family. The comparisons are
`blsBlockMapData_of_finiteCoefficients`, using skew-symmetry of the Hilbert
pairing. It derives `KPSegmentEssentialSquareIntegrabilityStatement` from
`KPCasselmanSufficiencyStatement`, `KPSegmentJacquetStatement`,
`KPSegmentSocleHeadStatement` and `KPMetaplecticTensorProductStatement`.
