# Proof of split averaging and trace transfer

`Langlands.RealReductive.splitAverageTrace` proves
[`Langlands.RealReductive.SplitAverageTraceStatement`](SplitAverageTraceStatement.md).
The slice trace uses the covariance convention of R. E. Kottwitz,
*On the λ-adic Representations Associated to Some Simple Shimura Varieties*
(1992), (4.1), printed p. 660, with split action by `χ⁻¹` and tests covariant
by `χ`.

The proof uses `splitComponentProduct` to identify the group with the product
of the zero group and the central split component, following N. R. Wallach,
*Real Reductive Groups I* (1988), §2.2.2, printed pp. 48–49. The product Haar
measure pushes forward to Haar measure under this topological group
isomorphism.

The Cartan diffeomorphism from Wallach, Lemma 2.1.5, printed p. 44, and
Theorem 2.1.8(1), printed p. 46, gives a smooth coordinate `q` on the group by
projecting its Lie algebra coordinate onto the split Lie algebra. The
projection is a linear left inverse to the inclusion into the Cartan
`pSpace`. Since a split Lie algebra element `X` commutes with the Cartan
coordinate, right multiplication by `exp X` adds `X` to `q`. Evaluating at
the identity shows that `q` restricts to the inverse of the split exponential.
The split component is the closed set defined by `exp (q g) = g`.

For smoothness of the average, the proof chooses a ball in an exponential
chart and uses one compact set of integration for every point of that ball.
The set is the preimage in the split component of the test support multiplied
by the inverse of the image of the closed ball. On that compact set, the
inverse-character weight and the split coordinate are continuous. The
test evaluated at the product of the split exponential and the exponential
chart parametrization gives a jointly smooth kernel, so
`compactWeightedParameterIntegral` gives smoothness in the chart. Left Haar
invariance and centrality give the covariance law. The support on the zero
group is contained in the projection of the compact ordinary test support
under the product coordinates.

For surjectivity, a nonnegative smooth bump on the split Lie algebra is
composed with `q` and divided by its strictly positive Haar integral on the
split component. Multiplication by this cutoff lifts a covariant test to a
smooth ordinary test. Its support is contained in the image of a compact
product. The first factor is the support on the zero group. The second is the
split exponential of the difference of the bump support and the image of
the first factor under `q`. In the average the character weights cancel,
and invariance of Haar measure gives the cutoff integral one along every
split coset.

For trace transfer, the proof transports the vectorwise integral to the
product and uses Fubini. The scalar action of the split component supplies
the inverse-character weight, giving the same integrated operator on the
slice. The trace equivalence uses that operator as the witness in both
directions. Haar uniqueness supplies the positive ratio for a second
full-group Haar measure. Scaling the integrated operator by that ratio
scales its trace by the same factor, and scaling by its inverse proves the
reverse implication.
