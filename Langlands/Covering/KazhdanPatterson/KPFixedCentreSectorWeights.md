# Traces of products on a family of central summands

For a family $C$ of subspaces of the automorphic Hilbert space and local
factors $F$, `HasKPSectorWeights` asks that each member be irreducible,
that its action on the split quotient have the central character of the
reference test, and that its weight be a trace value of $F$ with that
character and central measure. The definition imposes no summability
condition by itself.

`HasKPCentralAction.quotient` transfers the action of the full centre to
the split quotient when the characters agree under projection. A quotient
central element has a lift by surjectivity, and `kpTraceSplit_center_iff`
shows this lift is central. Applying the full central action to the
underlying vector gives the asserted scalar action on the summand.

`KPTraceCentralTest.RealizesCut.sectorWeights` applies to a trace-class
cutoff operator realizing the product, with compatible characters on the
centre and coefficient group and a chosen `IsKPSectorExpansion`.
The resulting diagonal weights satisfy `HasKPSectorWeights` and sum
absolutely to the operator trace. Indeed, the central transformation law
for the image forces the full central character and hence genuineness.
`kpSplitCentreQuotientAction.discrete_range` supplies the discrete range
hypothesis for the expansion. On each summand the quotient action above
and `KPTraceCentralTest.RealizesCut.summandWeight` give the required
character and trace.

`HasKPSectorWeights.unique` gives equality of two weight families for the
same factors, reference test and Haar measure under the stated rational
splitting, finiteness, topology and measure assumptions. The proof uses
`HasKPTraceValue.unique` separately on each summand. Orbit continuity
descends through the quotient map. The character of the reference test is
trivial on the rational part of the centre, and both maps in the product
projection are surjective.
