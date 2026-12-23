# Principal comparison over a common base field

`GLComparison.sharedRowsOver F` takes the ordinary parabolic charts at the
zero ordered label and pairs them with the GL cuts. Its Levi rows are the
measured restrictions of individual ambient rows over \(F\). The GL matrix
field can be different from \(F\).

`LocalSystem.principal_of_base` is a conditional reduction to the results
listed in `GLComparison.BaseSteps`, the chamber conditions over \(F\), a
rational presentation of the matching tests, and the packet and induction
inputs in its signature. The reduction uses the following two arguments.

* Incidence and repleteness give coset descent on the chosen Levi rows.
  Passing from cosets to deep matching, lifting tests, and applying the
  Jacquet trace comparison give the Jacquet identity.
* For every restricted Levi row the lifting lemma places its weights in
  the span of the ambient rows. Row descent gives matching constant terms.
  The chart hypotheses follow from the matrix involution, second countability
  and unimodularity of the ordinary radicals via the chart lemma in `BaseSteps`.
  The two trace formulas and induction then give the induction identity.

Both arguments use exactly the same rows. The normalized reduction combines
the identities using the signs and measures of `PrincipalExtension.normalized`.
`RationalPresentation.spec` supplies the comparison of matching tests between
keys. Applying `principal_of_aubert` with the original character relation gives
the `Principal` predicate at the output key.
