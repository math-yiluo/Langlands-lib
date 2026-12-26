# Proof of the geometric expansions on proper Levis

`geometricLeviExpansion` proves `GeometricLeviExpansionStatement`. It
follows the proof of Theorem 10.1 in James Arthur, *A stable trace
formula I. General expansions*, §10, pp. 132–136: first the difference
(10.6) of the two left hand sides is shown to equal the difference
(10.7) of the two right hand sides, then (10.3) and (10.4) are separated.
The proof uses the theorems `geometricTrace`, `leviExtensionSum`,
`leviCorrespondence` and `leviDatumRows`, which prove
`GeometricTraceStatement`, `LeviExtensionSumStatement`,
`LeviCorrespondenceStatement` and `LeviDatumRowsStatement`.

## The joint difference

`compare_levi` proves the first conjunct `LeviComparisonFormula`.
`leviExtensionSum`, applied to the smaller expansions
`LeviComparison.expansion`, the fixed-test support and the elliptic
pair classes, gives the extension expression (10.8) for the weighted
sum of the auxiliary gaps, together with finite support of the
summands against \(B\). With this support and the support of the target
rows \(Y\), `leviCorrespondence` applies the pointwise formula, removes
the Levis excluded by the vanishing input of Theorem 9.1 and changes the
Weyl ratios. This rewrites (10.8) as the sum of the rows \(Y\) of
(10.9), minus the stable correction in the quasi-split case.

In the quasi-split case the stable correction is a sum over the Levis
of the quasi-split realization. The lemma `LeviComparison.stable_sum`
transports it back to the Levis of \(G\): the bijection `labels` with
`ratio` reindexes the sum over Levis, and for each Levi the bijections
of data and of stable indices in `rows` reindex the two inner sums,
with weights, coefficients and stable values matched by `rows` and
`stable`. The lemma `LeviComparison.stable_support` carries the finite
support of the stable summands, supplied by `leviCorrespondence`,
through the same bijections, which gives the support assertion of
`LeviComparisonFormula`.

For the trace, the matched-test part of `geometricTrace` identifies
(10.6) with the weighted sum of the auxiliary gaps
`T.lowerValue e (g e) - A.C.lowerForm orbital e (g e)` on the matched
tests \(g\) supplied by `Inputs`. The joint comparison is applied with
the rows `rows f j`, built from `weightedRows`. At each proper Levi
`leviDatumRows`, under `WeightedInputs`, supplies the support of these
rows used in the comparison, converts the sum of the rows into the
endoscopic sum on the extended orbital domain, and gives the finite
support of `aEnd γ * I j γ f`, the first conclusion of the statement.
Together this proves the equality of (10.6) and (10.7), and in the
quasi-split case the finite support of the stable summands at each
Levi and datum.

## The individual formulas

Outside the quasi-split case the stable correction is zero on both
sides, which gives (10.3) directly. In the quasi-split case
`invariant_eq` identifies the left hand side of (10.3) with the
invariant difference, by the part of `geometricTrace` asserting that
the endoscopic trace is the invariant trace and by the definition of
the endoscopic form. At each proper Levi the quasi-split part of
`leviDatumRows` and the identification of the local weighted values
on the ordinary domain turn the endoscopic sum into the invariant
weighted sum, so the given invariant expansion in `InvariantInput`
gives (10.3). Cancelling this term from the joint difference gives
(10.4).

Finally, under `StableLocal`, `identity_eq` evaluates each row sum at
its identity datum: every proper datum contributes zero, since its
distributions vanish, and the identity datum has weight one. This
gives (10.5). `identity_null` shows that the local stability assumption
kills each summand of the identity expression on a stably null test,
so the expression vanishes there.
