# Ordered transfer and the scalar comparison at one place

`SwapRealizationStatement` gives two inputs to the scalar argument for
AGIKMS Theorem 1.10.5(2) from a common set of comparisons. They are
ECR2 for every co-tempered parameter of the given group and
`SwapAnalysis` for the same packet table, operators, Aubert family and
field models. This is an internal reduction linking §§5 and 6 and the
operator comparisons of Appendices A and B.

Assume `OrderedAubertStatement`, `L.TemperedInput G`, packet coordinates,
and the assignment, sign and virtual character identities `U.Assigned`,
`U.Star`, `U.Virtual`. Fix `StarCommonField` and the family of group
models defining `U.J`. The further hypotheses in `SwapRealization` are
as follows.

* For each co-tempered key over this extension up to the ambient
  standard degree, use `AubertFamily.OrderedData` with the stated models.
  Its permutation implements trace exchange and the component comparison
  on the row. The choices at different rows need no prior identification.
* For every co-tempered presentation in `InRange`, use
  `ArthurPresentation`. On each inducing class this requires a generic
  realization of the actual normalized operators with `ArthurOperatorData`
  over the ground field and its fixed additive character. The common
  closure presentation of the ground field is `baseExtension A.P.F`.
  The GL block automorphisms are involutive on the occurring labels and
  give the specified action of the lifts on the Levi. The Whittaker
  twists on the standard modules are given, with the Levi product
  identity for every system of twists descending from them.
* For each such presentation with co-tempered residual parameter,
  consider every tempered presentation with the swapped residual key
  and correspondingly swapped field classes at each GL position.
  `MatchedInductions` asks for one matching of the residual labels and
  the comparison of the full inductions, via `FullAction.Induces` or
  `TerminalAction.Induces`. In the one-block case it also asks for the
  Aubert operator model with descent and ordinary or componentwise
  pieces at each inducing occurrence, and `ArthurPresentation` on the
  tempered side.

The assertion does not construct the ordered transfer geometry,
analytic normalizations, product identities or induction comparisons.
It does not require either the desired scalar action on the summands
or a preselected permutation or component identification beyond the
ordered data.
