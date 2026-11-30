# Comparison of local character values under Iwahori contraction

`LocalCharacterComparisonStatement` asserts equality of the local character
values for an admissible representation and its admissible unnormalized
Jacquet module at a given element of a closed Levi subgroup. It assumes that
every open neighborhood of the identity contains a compact open subgroup
satisfying `IsIwahoriContraction` at that element. The values are those of
the two distribution characters in the sense of `HasCharacterValue`.

In `characterValue_eq_of_iwahoriContractions`, choose a compact open subgroup
so that its translate in the ambient group and the translate of its Levi
intersection lie in the two local-value neighborhoods. Each left translate of
a normalized subgroup indicator has integral one. Its integrated action
factors through the finite-dimensional fixed vectors, so the distribution
value is the trace of the compressed action. The Levi condition ensures that
the Levi element preserves the fixed vectors on the Jacquet side. The quotient
intertwining identity identifies its action there with the endomorphism on
coinvariants in
`trace_compressedAction_mul_of_iwahoriContraction`.

The statement isolates the trace-to-character step of W. Casselman,
*Characters and Jacquet Modules*, Math. Ann. 230 (1977), Corollary 3.5,
Lemma 5.1 and Theorem 5.2, printed pp. 103–104. The small-subgroup hypothesis
abstracts the basis supplied by Lemma 2.1 in the parabolic setting. The
retained source is `casselman-1977-characters-and-jacquet-modules`,
`Casselman--Characters and Jacquet modules--1977.pdf`, SHA-256
`281d6e9f98c1b161bb4b357646bdca21aa51dbf076ff4c4d17ecd112f3ccaa49`.
