# Applying the induction at the chosen summand

`starReduction` proves the conditional [scalar reduction](StarReduction.md). It applies `StarSelectStatement` with the highly non-tempered existence hypothesis to the given inducing occurrence and the realized splitting. It keeps all the resulting data in a `StarSelection` $U$, in particular the operator that must occur in the diagram. The goal is now [the equation (⋆)](StarEquation.md) for this same $U$. The Artin quotient must extend holomorphically to zero with value the ambient pairing for even Arthur length and the ambient pairing divided by the residual pairing for odd length.

The local claim `solve` applies to any marked presentation on the fixed packet table. Its `PureCoordinates` hypothesis gives membership in the specified family, a good block presentation, equal length parity for blocks with the same Weil label, and an equivalence naming the irreducible Weil classes. With the trace catalog and the assumed induction steps, these are precisely the inputs for `StarPacketFamilyStatement` to give the equation.

If the inducing parameter has empty bad part, `solve` applies directly to $U$. Otherwise the removal data at $U$ and the gamma factor hypothesis allow the proof to apply [GoodPartReductionStatement](GoodPartReduction.md), the formal reduction corresponding to AGIKMS Lemma 7.1.1. There are two cases.

* For a smaller marked presentation `Z`, the removal data supply pure coordinates at `Z.Y`. Applying `solve` there gives the smaller equation. The reverse implication `Z.equation.mpr` gives the equation at $U$.
* At the [exceptional split plane](GoodPartEndpoint.md), the Levi convention excludes the smaller presentation. The final conjunct of the reduction already gives the equation at $U$, so no pure coordinates are needed there.

Thus the proof uses the conditional induction of AGIKMS §§7.2–7.6 only on marked presentations with pure coordinates.
