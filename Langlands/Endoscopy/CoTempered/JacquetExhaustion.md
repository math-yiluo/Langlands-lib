# Exhaustion of the inducing multisegment at degree zero

This is a degree argument for the full Jacquet step of [AGIKMS, §§7.4–7.5, pp. 129–132 and Appendix C.5, pp. 177–178](https://arxiv.org/abs/2410.13504v3). It concerns the case where the **residual block multiset** is empty. The inducing multisegment is assumed to contain the segments of the negative string.

`JacquetEndpoint.chain` uses `mem_residualA`. A bottom block of length greater than two would contribute a predecessor, while a bottom block distinct from the top would survive. Hence both lengths are two. The balance identity then identifies the entire original multiset with $m$ copies of this one block.

`InitialFamilyShape.degree_strings` counts the coordinates of the Arthur presentation using the equivalence in the shape. A block of length $d$ contributes $d$ weights of Deligne length one, each of the degree of its Weil representation. This computes the total degree using the dimensions of the chosen representatives.

`JacquetEndpoint.weight` sums the degrees of the positive segments, before adjoining the reflected pieces. For $k>0$ the removed segments consist of $k-1$ singletons and one segment of length $s+1$. Their weight is $(k+s)\deg(\delta)$. The singleton Weil label match gives equality of $\deg(\delta)$ and the dimension of the representative of the chain label by simultaneous conjugacy. Thus `dim_residualA` and the vanishing residual multiset give exactly twice the removed weight for the original parameter degree.

On the ordinary side `Realizes.degree_eq` gives the tempered degree plus twice the weight of the entire multisegment. Writing it as the removed segments plus a complement, `exhaust` shows that both the tempered degree and the weight of the complement vanish. Every segment has positive degree, so the complement is empty. `exhaustedModels` now applies `JacquetEndpoint.models` at Arthur length one. The hypotheses concerning the direct sum, ordinary parameter theorem, basis and Weil identifications, and initial family sum are retained explicitly.
