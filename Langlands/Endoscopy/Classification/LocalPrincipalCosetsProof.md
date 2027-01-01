# Matching lifted tests by summation over the Levi rows

`PacketTable.GLComparison.principalCosets` proves
[`PrincipalCosetsStatement`](LocalPrincipalCosets.md). Given
`A.CosetDescent`, any matching Levi tests yield matching lifts at all
sufficiently large depths, as specified by
[`A.DeepMatching`](LocalPrincipalLifts.md). The existence of the geometric
data in `A.CosetDescent` remains a hypothesis.

## From single cosets to tests

`principalCosets_of_expansion` uses the simultaneous expansion
[`Jacquet.DeepLevel.deepCosets`](../../Representation/Jacquet/DeepCosetsProof.md)
through two instances of `DeepCosetsStatement`, supplied by
`principalCosets` at the universes of the ordinary and twisted groups.
For a level \(C\) chosen by coset descent and a test \(f\), the
expansions have the form
\[
 f=\sum_{h\in S}c_h\,C.\mathrm{base}(h),\qquad
 C.\mathrm{lift}(n)=\sum_{h\in S}c_h\,C.\mathrm{image}(n,h).
\]
Every \(h\in S\) satisfies \(f(h)\ne 0\), exactly where the single-coset
identities apply. On the twisted group the linear pullback along
`Y.target.symm` preserves this expansion with the Haar measure mapped
to the matrix group. On the ordinary group the ambient measure is
the comap to the open connected subgroup.

For each orbit, compose `weightedRestriction` with `integrateForms` and
multiply by the discriminant. The resulting linear form evaluates to
`Orbit.value` by definition. The integrability field of the orbit
justifies this use of linearity. Since the coefficients agree,
`expand` transfers equality of two linear forms on the corresponding
cosets to equality on the full Levi and ambient tests.

## Summing the rows

Fix matching Levi tests. Take the levels, nonzero scalars and depth
condition from coset descent. For each sufficiently large depth and each
ambient row, keep the lists of Levi rows and their source maps
\(\iota_{bj}\) fixed. Apply `expand` to each twisted source orbit and
the sum over its fibre. Multiply by its ambient factor and sum over
source orbits. `Finset.sum_attach` indexes this sum by members of
\(R.\mathrm{source}\), the codomain of the maps \(\iota_{bj}\).
Interchanging finite sums in `fibre_sum` evaluates the indicator of
\(\iota_{bj}(y)=t\) at its unique index \(t\). The result is
\[
  \sum_b\sum_j\sum_{y\in L_{bj}.\mathrm{source}}
  \Delta_R(\iota_{bj}(y))\,y(\varphi).
\]
Here \(y(\varphi)\) denotes the orbit value. The lists retain their
multiplicities, even if several terms map to the same \(t\).
The factor law replaces the coefficient by
\(\chi_b^n\Delta_{L_{bj}}(y)\). Matching on each Levi row replaces its
weighted source sum by the ordinary target sum. A second application of
`expand`, now to the ordinary target forms for each label, identifies
these with the ambient target sum on the corresponding lift. Linearity
combines them into the ordinary target sum on
\(\sum_b\chi_b^n C'_b.\mathrm{lift}(n)\).
This proves `Row.Matches` with the original levels, scalars and
eventual depth condition, including when a list is empty.
