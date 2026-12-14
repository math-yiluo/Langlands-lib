# Truncating the positive adjoint exponential

`Langlands.RealReductive.positiveAdjointExp` proves `PositiveAdjointExpStatement`. By the bracket grading, $D=\operatorname{ad} X$ sends vectors of weights at least $c$ into weights strictly above $c$.

For each index $i$ count the basis indices whose weights are strictly below $w_i$. This count strictly increases along any nonzero matrix entry from column to row. Induction on $n$, expanding the vector before the last application of $D$ in the basis, shows that coordinate $i$ of $D^ny$ is zero when the count for $i$ is less than $n$. Thus $D^N=0$ for the cardinality $N$ of the basis. The exponential series reduces to the finite sum through degree $N$.

Every power preserves any subspace stable by $D$. Every positive power also sends weights at least $c$ strictly above $c$. The first assertion passes to the finite sum, and the second passes to the sum after subtracting the constant term. Hence the exponential is upper with identity graded map. Replacing some of its columns by identity columns preserves both properties, so the resulting determinant is one by `IsUpper.det_gr`.
