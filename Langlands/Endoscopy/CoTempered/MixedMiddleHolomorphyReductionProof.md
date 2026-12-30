# Twisted holomorphy on the split middle block

`mixedMiddleHolomorphyReduction` proves
[`MixedMiddleHolomorphyReductionStatement`](MixedMiddleHolomorphyReduction.md).
It deduces `MixedMiddleHolomorphyStatement` from `CoTemperedHalfShiftStatement`
and `MixedMiddleFactorsStatement`. The first input controls the two exchanges
at the half shifts. The second compares the fine normalizing factors to
the factors for the reference pair.

Write \(P\) for the complementary row, \(R\) for the base row and
\(Q=R|\det|^{-1/2}\times R|\det|^{1/2}\). The pinned pullback puts
\(Q\circ\theta\) before \(P\circ\theta\). The map `thetaBlockIso` applies
the given block equivalence at the reversed index. The twisted action on
\(Q\) identifies the first block with the indicated two-block induction.
The action on \(P\), followed by the one-block induction equivalence at zero,
identifies the second block with the one-term induction of \(P\).
For each induction, `realShiftIso` uses `twistedProductInduced_eq_induced_real`
to identify the complex-parameter model with the real-shift model used for
induction in stages. The parameter identities here are the images of
\((-1/2,1/2)\) and \((0)\) under the inclusion of the reals in the complex
numbers.

Both rows are admissible. Admissibility is preserved by induction and
transport across the two equivalences. Applying
[`exists_bijective_middleFineValue`](MixedFineValue.md) to the base row
and the complementary row gives the bijective value for the refined permutation.
With the comparison of factors,
[`IsRefinementUnit.exists_bijective_referenceValue`](MixedReferenceDescent.md) supplies a
bijective value for the coarse interchange with the prescribed reference
blocks. In this step the reference second block in the original order is
the distinguished row `tgt`, while the unnormalized integral acts on
the induction with second block \(Q\).

Finally `twisted_of_bijective_reference` composes the pinned pullback, this
value, the identification of the permuted reversed shape with the original
shape, and the induced block equivalences. At zero the parameter is
unchanged and the transposition undoes the reversal. The resulting linear
automorphism has the factorization required by `IsReferenceTwistedValue`.
