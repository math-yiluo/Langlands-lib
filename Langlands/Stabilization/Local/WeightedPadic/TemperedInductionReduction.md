# Tempered twisted induction at parameter zero

`TraceCriterion.InductionReduction` separates two inputs to the compact test
identity `TraceCriterion.Induction`. It is an internal implication between
Library statements, derived from the normalized induction construction.

* `NormalizedExponentAnalyticTemperedStatement` identifies the condition on
  normalized Jacquet exponents with the matrix coefficient condition on
  irreducible subquotients for unitarizable admissible representations of
  finite length. Both the inducing and the induced representation need this
  comparison.
* `CentreInduction.NormalizedTrace` computes the trace of the compact picture
  on a test whose normalized constant term is represented by the given Levi
  test. Only its specialization to parameter zero is needed here.

The remaining representation-theoretic content of the implication is to put
that compact picture in `TemperedOmega`. This calls for comparing its ordinary
translation action with normalized parabolic induction and constructing a
positive definite form preserved by the group and the twisting operator. The
conclusion uses the same representation for every pair of tests.
