# Quotient normalization of product orbital terms

`orbitTensor` identifies the stabilizer of the pair with the product of
stabilizers. Continuity of the two actions gives closed stabilizers.
For each term `subgroupMeasure` identifies the measurable structure in
its compatibility witness with the Borel structure on the subgroup.
`quotientPair` then applies `prodQuotientMeasure_isCompatible` from
`Langlands.Analysis.Local.QuotientProductCompatibility`, using the
product subgroup measure `prodSubgroupMeasure` and the transport of the
two quotient measures' product under the inverse of
`leftQuotientProdHomeomorph`.

On quotient representatives the product orbital map splits into the two
orbital maps. Consequently a pure tensor pulls back to a product of
integrable functions in separate variables. `exists_eq_sum_tensor`
from `Langlands.HarmonicAnalysis.Distribution.TensorProductProof`, which
writes every Schwartz–Bruhat function on the product as a finite sum of
pure tensors, extends integrability to every test on the product. This constructs the
term with the specified point and weight. The formula for its integral
follows by the same finite decomposition, transport of the integral and
the product integral formula for separate variables. Finally, transport
by the measurable equivalence takes the inverse image of a rectangle to
the rectangle of the two inverse images. `Measure.prod_prod` gives the
volume equality.
