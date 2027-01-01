# Regular operators for block-preserving permutations

`ArthurPermutationsStatement` is an internal version of the permutation
comparison in the maximal reduction. It uses the regular subgroup comparison
and the untwisted GL identity on row models.

Fix chart splittings and regular lines in range. For each selected model
with at least two GL blocks, `ChosenRegularMerge` requires a merged GL
induction with a closed block parabolic and a locally compact
nonarchimedean group. For every block-preserving permutation the data
`Presentation.ArthurMerge` give a lift, a GL operator and a regular
realization of that operator on the merged induction. Each inducing
occurrence gives the compatibility `SubgroupData` with the corresponding
ambient action. The residual representation is the inert factor, and the
homomorphism from the merged group is common to the permutations. The
GL operators must satisfy `RowModel` in outside-first order.

The conclusion `ChosenPermutations` supplies normalized permutation
comparisons on all the selected presentations, as required by
`ArthurChartCutsStatement`. The construction of the subgroup geometry and
of the GL row models remains a hypothesis.
