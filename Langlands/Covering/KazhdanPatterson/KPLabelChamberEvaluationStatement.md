# Evaluation from constant terms on a joint level

`KPLabelChamberEvaluationStatement` gives a Lie atlas on the full pure archimedean subgroup of the rank-two, twist-zero cover. Fix a nonzero finite invariant quotient measure, a label space, and a joint level built from selected finite places with local splitting data and tame lifts elsewhere. For any continuous label action at infinity and smooth manifold test integrated against Haar measure, consider the resulting operator from the label space into quotient L².

The hypothesis is a bound at this same level. Fix a `TraceChamber` and, for each growth degree, a countable family of continuous real majorants whose squares are integrable and whose absolute values are at least one. For every joint fixed vector in the label and every `TraceSmooth` representative of that degree, the chamber's selected constant term must be bounded in absolute value by a scalar times the absolute value of one family member. The index and scalar may depend on the representative. Cuspidal representatives have zero main term by `TraceChamber.mainTerm_cuspidal`.

Then on joint fixed vectors the operator has evaluations given almost everywhere by continuous linear forms on the label space, with squared operator norms bounded almost everywhere by an integrable function. The exceptional set for the representation of each output may depend on the input.

The reduction combines finite-level extension of archimedean tests and `exists_traceSmooth` with `TraceChamber.bounded_sub_mainTerm`. Commutation with the finite action keeps the integrated vector at the same level. This yields the countable bounds used by `KPLabelManifoldGrowthStatement`. The assertion leaves the constant term estimate as a hypothesis, including for noncuspidal vectors.
