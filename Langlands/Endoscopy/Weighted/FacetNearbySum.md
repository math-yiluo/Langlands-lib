# Finite sums of translates in a nearby facet

`TameCommonFacets.nearby_sum` compares two pairs of singleton tests.
One comes from a nilpotent vector \(X\) of the common grade at an
admissible pair \((v,d)\). The other comes from projecting a translate
of \(X\) to a nearby grade of strictly greater depth. In each field
sum the translates of both tests by lifts of the same finite residual
group at the **original** position. The sum for the nearby singleton
equals the sum for \(X\) multiplied by the size of the higher-weight
space. This is an equality of functions on the two rational Lie algebras.

## Translation by compact elements

`Compact.sumTranslates` chooses one lift in the compact subgroup for
each element \(g\) of the residual group \(H\), using surjectivity of
the reduction. It sums the function evaluated at the translates of
its argument by those lifts. For an inflated test, `sumTranslates_inflate`
and `Compact.inflate_smul` give the inflation of
\[
                 z \longmapsto \sum_{g\in H}\varphi(g\cdot z).
\]
This includes arguments outside the lattice, where both functions
vanish. Thus the sum on inflated tests is independent of the chosen
lifts. `CommonModel.sumTranslates` performs the two sums in parallel
using the two reductions onto \(H\).

## Counting the higher-weight coset

For a finite set \(A\) in the grade, suppose every \(Y+a\) for
\(a\in A\) belongs to the orbit of \(X\). The indicator of \(Y+A\)
is the sum of the singleton indicators since translation by \(Y\)
is injective. If \(Y+a=b\cdot X\), reindexing the group sum by
\(g\mapsto b^{-1}g\) gives the same sum for this singleton as for
\(X\). Interchanging two finite sums therefore gives the factor
\(\#A\). `Compact.sumTranslates_coset` carries this calculation to the
rational Lie algebra.

Assume the rank and prime bounds `Module.finrank ℤ D.X ≤ N` and
`WaldspurgerGood N (ringChar k)` and a maximal apartment in the first
chart. The proof applies `nearby_nilpotent` in `FacetOrbitTests` with
`GradedNilpotent.gradedNilpotentRaising`. This gives a residual
translate \(Y\) of \(X\) of weight two and a common direction \(m\).
The entire translate of the space \(A\) of weights greater than two
lies in the orbit of \(X\). Its cardinality is positive since \(A\)
contains zero and the grade is finite.

For every positive rational bound on the step, the same result supplies
a smaller positive rational \(\delta\) with denominator prime to the
residue characteristic. The new admissible pair is
\((v+\delta m,d+2\delta)\), with the old pair in the indicated cell
closure. In both fields the projected singleton at that pair inflates
to the old coset test. Rewriting by this equality before taking the
sums permits the use of the original compact groups in both sums.
The argument uses only the common facet data and finite group actions.
