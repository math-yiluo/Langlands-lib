# Globalizing the residual group in a proper Levi

In `Langlands.Global.ClassicalMatrixModel`,
`SplitBCGenericGlobalizationBelow F b bound` restricts the field, family
and standard degree in
[`SplitBCGenericGlobalizationStatement`](SplitBCGenericGlobalizationStatement.md).
For the symplectic family it ranges over ranks \(n\) with \(2n+1<\mathrm{bound}\).
For the split odd orthogonal family it ranges over \(2n<\mathrm{bound}\).
When the bound is the standard degree of the ambient group, every proper
standard Levi removes at least one pair of general linear blocks from the
standard representation, so its residual group lies in this range.

For each such rank and irreducible representation square integrable modulo
the center, require a number field \(K\), a finite place \(u\), and a
topological field identification \(F\simeq K_u\). For every choice of
central quotient data as in the unrestricted statement, there must be
a discrete globalization `P` with equivariant map `Tu`. For each choice of
general linear cuspidal spaces `D`, the same `P` must have a generic
global parameter in the sense of `IsGenericGlobalParameter`. This includes
matching the spherical eigencharacters through the standard multiset at
every finite place away from \(u\). Each general linear summand must admit
an irreducible admissible local component at \(u\) with a nonzero
equivariant map into that summand. Identifying their combined parameter
with the local packet at \(u\) is a separate compatibility condition.

The theorem `splitBCGenericGlobalizationBelow_of_statement` specializes
the unrestricted assertion to `F`, `b` and each allowed rank. Its proof
needs no change of the automorphic witnesses.

## Source and scope

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), §2.3, (2.3.4) on p. 80 and Lemma 2.3.2 on
p. 84, applies globalization to the residual factor. The generic parameter
and the comparison away from \(u\) come from the proof of Lemma 6.2.2 and
Corollary 6.2.3, pp. 309–317. This degree restriction uses the same matrix
and automorphic formulation, including the rank-zero conventions, as the
unrestricted statement. Literature `arthur-2013-endoscopic-classification`,
PDF pp. 96, 100 and 325–333, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
