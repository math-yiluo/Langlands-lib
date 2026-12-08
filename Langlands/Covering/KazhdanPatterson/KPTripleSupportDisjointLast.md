# The Jacquet support criterion with a disjoint last block

Module `Langlands.Covering.KazhdanPatterson.KPTripleSupportDisjointLast`.

`KPDisjointWeakCuspidalSupports X Y` means that no weak class occurs in both
a weak cuspidal support of `X` and a weak cuspidal support of `Y`. The two
representations may have different ranks. The condition is symmetric.

## Diagonal support matrices

A support matrix entry is supported in both the row sum and the column sum.
`IsKPSupportMatrix.entry_eq_zero_of_disjoint` uses this fact to show that an
entry must vanish when the corresponding factors have disjoint weak cuspidal
supports.

`IsKPSupportMatrix.triple_eq_zero_of_disjoint_last` treats the ordered triple
`(X, Y, Z)` when the weak cuspidal supports of `Z` are disjoint from those of
both `X` and `Y`. The entry lemma eliminates the off-diagonal entries in the
third row and column. The Jacquet head condition supplies a class in every
nonzero initial row sum for `Y`. If the class is absent from the support of
`X`, the entry from the second row to the first column vanishes. Uniqueness of
the support of `X` equates its row and column sums. Cancellation then gives the
remaining off-diagonal vanishing.

`KPJacquetInductionSupportCriterionFor.tripleMultiplicityOne_of_disjoint_last`
applies the support criterion to the diagonal matrix condition. When `X`, `Y`
and `Z` are irreducible, it gives multiplicity one for a metaplectic tensor
product of these factors in the Jacquet module of its normalized induction
along the inducing parabolic.

## Mathematical origin

Weak cuspidal support is defined in Kaplan–Lapid–Zou, *Classification of
irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field*, §5.4. The matrix criterion uses the
coordinate form of their geometric lemma in §5.5, following Proposition 5.7
and leading to the multiplicity calculation in Lemma 5.8, pp. 1070–1071.
The three-block calculation applies to the overlap configuration of
Proposition 7.4, p. 1083. The last factor can be the part of the second
segment lying to the right of the first segment. The first class of the first
segment can then distinguish the first segment from the intersection.
[Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
