# Proof of the diagonal laws for orbital trace parameters

Fix a compact trace set $C$ at a finite place. Assume that the local test quotient there is finite dimensional, and fix a Shalika representative $g$ as in `TraceDiagonalCoordinatesStatement`.

`traceDiagonalCoordinates` uses the two filter equalities from `traceSpanFilter`, one for ordinary rows and one for stable rows. For either family $r$ let $R$ be the ambient strongly regular locus. On `nearIn` for the span of $r(R)$, a Shalika representative preserves evaluation against any fixed test class eventually. The filter equality expresses this filter as the lift of the neighborhoods of $C$ by

$$
U\longmapsto \operatorname{span}\{r_i\mid p(i)\in U,\ i\in R\}.
$$

This map is monotone. In `row_evaluation`, `mem_lift'_sets` gives one such neighborhood for the fixed test. Each row of the displayed generating set lies in its span, giving the evaluation identity on the restricted index filter.

`traceGermImage` identifies the local geometric subspace with `supportedOn`. With this identification, `traceGermSpans` says for any subspace $N$ that the local space lies in $N$ precisely when the represented rows eventually lie there. Its stable assertion gives the same criterion for the intersection with `stableDual`. In each case the criterion and the evaluation identity are the hypotheses of `rowGermCoordinates`, which yields interpolation, recovery and independence.

Apply the basis inclusion formula from the stable case to the full geometric space. For each ordinary coordinate, `stable_combination` composes that coordinate with $g$ restricted in codomain to the geometric space, using the range clause of `ShalikaRepresentative`. This composite is linear and thus takes the finite stable row combination to the same combination of ordinary coordinates. Substitution gives the matrix identity simultaneously for all ordinary coordinates at every index where the basis inclusion formula holds. Only the stable basis in this identity must be finite.
