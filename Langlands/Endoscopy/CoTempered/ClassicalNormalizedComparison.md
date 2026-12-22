# Normalized comparison for realized classical parabolics

Let \(C\) be a classical system on a locally compact totally disconnected
Hausdorff group \(G\), with a connected rational realization \(D\) over a
nonarchimedean local field. `D.normalizedComparison` supplies two results.

* `series` places each irreducible smooth representation in the indicated
  enlarged universe in some rational series of the chart.
* `maximal P h` gives the comparison in the classical coordinates already
  chosen by \(C\) for the maximal proper member \(P\).

The second result is a `ClassicalLevi.RationalData.Normalized` record.
Its `pointJacquet` and `pointInduction` fields are natural isomorphisms
for normalized Jacquet restriction and induction after pullback along
the chart and the Levi point equivalence. `standardJacquet` and
`standardInduction` compare with the standard coatom coordinates, using
the conjugated Levi equivalence. The two modulus formulas identify the
closed restriction characters of the radicals under the same coordinate
changes. The `positive` field tests the scalar cocharacter against each
restricted root in a parabolic root presentation. The `occurs` field
identifies classical occurrence of a tensor factor with both represented
and standard occurrence.

The construction uses the explicit isomorphisms in `RationalMaximal`.
The other fields are the corresponding clauses of `rationalTransport`
in `RationalTransportProof`, applied to the chart and to `D.data P h`.
The local nonarchimedean group instance follows from van Dantzig's theorem.
