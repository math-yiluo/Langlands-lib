# Quadratic norm signs over locally compact normed fields

`QuadraticSign.exists_sign` gives the continuous character of the multiplicative group of a locally compact nontrivially normed field of characteristic zero that is $1$ on norms from a given quadratic extension and $-1$ off the norms. This is the quadratic character used in Kaletha's signed orbit construction.

Multiplicativity reduces to the product of two non-norms being a norm. In the ultrametric case the norm valuation makes the field a nonarchimedean local field. We use `Langlands.LocalClassField.mul_mem_range_norm_of_finrank_eq_two`, transporting the fields to universe zero for that result. Distances to a dense sequence distinguish points of the proper metric base field, and the extension is finite dimensional. Thus both fields are small. The induced norm on the small base is isometric to the original one. The ring equivalences preserve the degree, Galoisness and the norm map.

In the remaining case completeness gives henselianity and the archimedean dichotomy of `HenselianArchimedean.exists_of_isHenselianValuedField`. In the algebraically closed case every unit is a square. In the real closed case the negatives of two nonsquares are squares, so their product is a square. Squares are norms by the norm formula on scalars.

Finally the derivative of squaring at $1$ is nonzero. The inverse function theorem puts a neighborhood of $1$ inside the squares. This gives continuity at $1$ and hence everywhere.
