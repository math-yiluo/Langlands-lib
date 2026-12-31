# Common descent data for the elliptic and cuspidality arguments

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 34 and 38, proves cuspidality in Proposition 3.1 by applying
descent to induced arguments. In the central unipotent calculation
on pp. 31 and 36 the condition \(f_v\in\mathcal H^0\) kills the
parabolic terms, while the elliptic terms require results on cuspidal
functions. For a chain \(R\subset M\subset G\) we derive a link
between the descent data for cuspidality and the hypotheses used in
`LocalEllipticTop` for elliptic comparison and support. The descent
identities are inputs. The conversions do not require the comparison
or stability conclusion at \(G\).

## Comparison

Fix `T : Twisted.InducedRows C P U K E V Λ` for the inclusion
`U` of \(R\) in \(M\). `ComparisonDescent.diagram` extracts the
intermediate Levis, their two inclusions, the lower triplets and the
split components. If a coefficient \(d_R^G(M,L)\) is nonzero, the
split components of \(M\) and \(L\) span that of \(R\). Since the
component of \(M\) is strictly smaller than that of \(R\), the
component of \(L\) differs from that of \(G\). This proves `selected`
by the domain condition in `T`.

`constant_eq_normalized` identifies each given normalized map with
the corresponding constant term from `DescentLaws`. On a representative
the two descended test functions agree pointwise by their normalization.
Surjectivity of the quotient map then gives equality on test classes.
This substitution gives `invariant` directly from ordinary descent.

For `component`, first commute transfer with the constant term on
one smaller endoscopic summand. The induced stable distribution belongs
to the allowed geometric subspace by `T.allowed`. Expanding
`individualDifference_eq` and cancelling the invariant term identifies
the comparison integral there with the individual endoscopic integral.
Now apply `T.individual` and identify all upper constant terms.
`endoscopic` uses `E.image` to express any geometric argument as a
sum of transfers and interchanges the two finite sums. The comparison
integral throughout is the one in `C.E`, with the same summands as in
`weightedDefect C`.

`ordinary` restricts both identities to regular orbital integrals.
`exists_ordinary` retains the given inclusion, including its source
space, when the rows are supplied existentially by
`HasInducedComparisonRows`. For one chosen summand `auxiliary` gives
`IndividualDescent`. It needs a target Levi, compatible restriction
and norm parameters, orbit representatives and the regular evaluation
identity for the given target constant term. The invariant identity
applies because the transferred stable argument is geometric.

## Principal stable row

`PrincipalDescent.regular` uses a `PrincipalDescent` for which both
paths to \(G\) agree on points of \(R\) and each upper inclusion
with split component different from that of \(G\) is proper.
Take a regular point for \(R\subset M\) whose image is regular in
\(G\). The path equality gives ambient regularity through each
intermediate Levi. `leviSemisimpleDescent` and `regular_of_ambient`
then give regularity in that Levi. For the stable identity,
`stable_induction` expresses the row in \(M\) by induction from \(R\).
Apply the given descent identity and `stable_row_independent` in
each summand to use the stable source of the corresponding lower row.
This produces `StableRegularDescent` with the original centre subgroups,
coefficients and local systems.
