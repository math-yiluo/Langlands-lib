# Determinant actions through a fixed tempered degree

This is an internal induction for the even orthogonal determinant action in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, Remark 1.6.2 and §1.10. The
range of tempered parameters follows Hypothesis 5.1.1. The argument uses
[component rows](ComponentEarlyRows.md) through the specified degree, the
strictly lower conclusions `Below`, the row and generator comparison
principles and bijectivity of the tempered pairings through this degree.

`GeneratorSupplements` requires a trivial split zero endpoint for each
table and regular Haar measure at the even orthogonal keys in range. In
the presence of a distinguished proper induction input it asks for
[ordered generator data](OrderedGeneratorTrace.md) at some positive-length
presentation of the parameter. When all presentations have length zero,
it asks in positive even orthogonal degree for either the determinant action
or an assigned isolation with the [provisional generator tests](GeneratorWords.md).
These geometric and isolated inputs remain hypotheses.

`GeneratorSupplements.actions` uses strong induction on standard degree.
At each index the corresponding row and the strictly lower conclusions give
multiplicity one and the local intertwining relation. The degree zero case
uses the trivial endpoint. The other even orthogonal cases use the
[generator criterion](GeneratorAction.md) as follows.

* For proper presentation data, the splitting and operator laws are
  available at every presentation. At the selected ordered presentation,
  the residual pairing, ECR2 and multiplicity one come from `Below`. On a
  positive even orthogonal residual index the induction hypothesis gives
  the determinant action. Together with pairing bijectivity these suffice
  for the ordered trace argument. The local intertwining relation converts
  the resulting operator tests to packet vanishing.
* A marked component action on a proper induction already gives the
  determinant action by `componentStageOfAction`, hence packet vanishing.
* The identity presentation in the isolation branch forces every
  presentation to have length zero. Use the action or the assigned
  provisional tests from the isolated clause.

The conclusion `GeneratorSupplements.tests` records the generator tests on
the identity presentation by applying the local intertwining relation to
the packet vanishing implied by the action. No co-tempered conclusion at
the current degree enters the induction.
