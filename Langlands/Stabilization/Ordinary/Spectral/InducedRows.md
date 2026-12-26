# Inversion on one inducing measure

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.13),
and §10, pp. 144–146, Proposition 10.7, use sums over proper Levis
and integrals over their discrete inducing data. This module isolates
the change of summation order and the comparison with the ordinary
inducing integral. It uses the simultaneous twist convention of §10,
p. 144, applied to the product labels on p. 145.

`InducedRows` selects one source Levi in `OrbitRows`. Its measure
is the sum, over discrete labels, of the pushforwards of the relative
twist measure `axis`. The field `le` requires inclusion. Properness is
imposed in the application to a tuple. The ratio
\(|W_0^M|/|W_0^G|\) occurs once, in the outer sum. There is no
additional Weyl factor in the inducing measure. The datum weights
enter both the stable row sum and the column coefficient.

`Pairing.induced_eq` uses the absolutely summable double series of
integrals for a pairing and its transpose. Switching the two discrete
indices identifies the sums at that Levi. `InducedRows.inversion`
applies this to each datum and passes the finite weighted sum through
the integral. `absolute` and `integrable` give integrability on the
two sides from the orbit estimates. `hasSum` expands the resulting
column integral into branch integrals by the sum measure formula and
the change of variables along each branch.

`UnitaryExpansion.Branches` embeds the ordinary spherical labels in
the extended labels. It requires a measure-preserving identification
of the twist spaces on each ordinary branch and almost everywhere
agreement with the product of `OutsideData.term` and the weighted
test at the ambient Levi. Thus the discrete coefficient and the
outside ratio use the ordinary normalizations of `splitTerm`.
The extra branches must have zero integrand almost everywhere.
`pair_eq` transports the ordinary `induced_hasSum` along the embedding
and uses uniqueness of the sum to identify the two integrals.
`UnitaryTuple.Inducing.induced` combines these comparisons using the
given bijection from the proper Levis of all components and its
agreement with the ordinary Weyl weights.

The orbit estimates and branch identifications are hypotheses. The
proof gives equality of integrals and makes no pointwise inference
from almost everywhere agreement.
