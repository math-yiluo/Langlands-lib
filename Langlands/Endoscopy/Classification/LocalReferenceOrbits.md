# Common comparison tests from ordered orbital transfer

This is an internal criterion for the comparison on the tempered and
co-tempered intersection in the construction for AGIKMS, *Local
intertwining relations and co-tempered A-packets*,
§5.4, Theorem 5.4.1, pp. 102–103 (arXiv:2410.13504v3).

For a side of the ordered splitting, `Side.PrincipalRows` asks that each
connected test have the same orbital integrals on the specified rows as
some test admitting a principal preimage. The representative may change.
For a component element `s`, `OrderedCuts.ReferenceTransfer` assumes
this condition for both ordered sides, realization of matching by the
orbital system, transfer of supported tests into `connectedProducts`,
and `PureImage`. The latter asks that the attained part of this space
be spanned by attained pure tensors.

Given a supported test matching a pure tensor, replace its two factors
independently by principal representatives. Each product of orbital
integrals stays unchanged, so the source is an `OverlapTest`. In
particular a supported element of the source orbital kernel qualifies
by matching the zero tensor.

For a general supported test, take a matching product-space element.
Induction on its expression in the span of attained pure tensors lifts
it to a linear combination of common tests. The original test and this
lift have equal source orbital integrals. Their difference is supported
and lies in the kernel. This proves `ReferenceTransfer.generates` in
the test space itself. Applying the linear map of simultaneous character
evaluations gives `spansSupport_of_orbits`.

Finally `referenceTests_of_orbits` uses these hypotheses at each
intersection key in the degree range and an action of determinant twist
on the original packets at even orthogonal keys. It yields the
`ReferenceTests` input of `LocalAubertReference`. Existence of the
transfer systems and the determinant actions remains an assumption.
