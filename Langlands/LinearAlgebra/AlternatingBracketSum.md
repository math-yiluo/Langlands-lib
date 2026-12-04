# Rearranging the bracket sum of a Chevalley–Eilenberg differential

The Chevalley–Eilenberg differential and Mathlib's exterior derivative write their
bracket terms with different indexings. The Library's differential
`Langlands.Archimedean.chevalleyEilenbergDifferential` sums, over positions
\(j\) and \(i<j\), the term \((-1)^j f(x_0,\dots,x_{i-1},B_{ij},x_{i+1},\dots,\widehat{x_j},\dots)\)
with the bracket put at position \(i\) of the tuple with \(x_j\) removed. Mathlib's formulas for
the exterior derivative on vector fields and for the alternatization
`AlternatingMap.alternatizeUncurryFin` put the bracket in front and index the pairs as
\((i,j+1)\) with \(i\le j\).

`sum_update_removeNth_eq_neg_sum_vecCons` proves that the first sum equals minus
\(\sum_{i\le j}(-1)^{i+j} f(B_{i,j+1},x_0,\dots,\widehat{x_i},\dots,\widehat{x_{j+1}},\dots)\)
for any alternating map \(f\) of \(q+1\) arguments, any tuple \(x\) of length \(q+2\) and any
family \(B\). The proof drops the empty term \(j=0\), reindexes the pairs \(i<j+1\) as
\(i\le j\) by swapping the order of summation, removes the two entries in the opposite order
(`Fin.removeNth_removeNth_eq_swap`), and moves the bracket from position \(i\) to the front
with `AlternatingMap.map_insertNth`, which contributes the sign \((-1)^i\).

The identity is a reindexing of finite sums, needed to compare the Chevalley–Eilenberg
differential of Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, second edition, I.1.1, formula (2), printed p. 7, and I.5.1, with Mathlib's exterior derivative.
