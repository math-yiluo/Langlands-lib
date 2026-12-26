# Extending the residual character identity

`Langlands.Endoscopy.CoTempered.orderedResidual` proves
`OrderedResidualStatement` (module `OrderedResidual`).

The proof first applies the two assumed implications to the grid condition
`Geometry.grid`. `OrderedImageStatement` turns `OrderedCuts.GridSpan` into
`OrderedCuts.PureImage`, and the second clause of `OrderedLiftingStatement`
turns `PureImage` into `OrderedCuts.SplitMatches`. The latter permits
simultaneous decomposition of a source test and its matching target in the
connected tensor span.

To put a test in that span, `expansion` uses the finite Schwartz–Bruhat
tensor expansion `SchwartzBruhat.exists_tensor_expansion` and cuts each
factor down to its clopen identity component. On the product of the two
components all values are unchanged. Off the product the original test
vanishes by its support condition (`Connected`), and each modified tensor
vanishes as well. `atKeys` commutes the two parameter transports of
`toKeys` with taking a pure tensor.

`split` applies `SplitMatches` to the transported test. The resulting
decomposition gives matches in the original table, since each tensor
of connected tests satisfies the support requirement of `Geometry.realizes`.
Injectivity of the transport identifies their sum with the initial test.
Thus `product` can apply ECR2 term by term. It uses linearity of the
weighted packet distribution on the source (`source_sum`), and the pure
tensor formula `Distribution.tensor_apply_tensor` for the tensor product of
the two stable distributions on the target, whose values on connected tests
are `Spectrum.connectedValue` (`stable`). This proves `Generic.ProductECR`.

For the even orthogonal case, `orbit_component` evaluates each orbital
integral on quotient representatives. Conjugating by an element of the
identity subgroup preserves membership in that subgroup in both directions,
so each integrand only sees the component of the given orbit representative,
which `Geometry.points` identifies with the prescribed component. This is
the field `Result.component`.

Finally `Geometry.smooth` supplies a matching connected product test for
each supported source test. Expand it into connected tensors with
`expansion`; `Geometry.realizes` keeps the orbital equations for their sum.
The matching relation of the table for that sum is literally
`ECR.Parabolic.MatchesSum` once the sum of tensors is rewritten pointwise
as the sum of the zero-extension tensors `Spectrum.tensor`. The
sum relation follows from `Generic.ProductECR.tensorRelation` applied to
the full product identity just established. It holds independently of the
choice of expansion, including at length zero. This is the field
`Result.transfer`.
