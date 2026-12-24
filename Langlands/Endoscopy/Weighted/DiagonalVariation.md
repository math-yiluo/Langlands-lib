# Equivariant variations with independent values

Fix the generator system $T$, its deck action $\delta$, a scalar basis $b$ and a nonnegative integer $N$. Use the traced root powers $R_{ij}$ of `DiagonalTraceRoot`, with $0\le j<n$. The variation indexed by $(l,i,j)$ starts in coordinate $l$ with the pair

$$
(t_{\rm true}^N R_{ij},\ R_{ij} t_{\rm false}^{md_l-N-j}),
\qquad d_l=T.\mathrm{degree}(l).
$$

`variation` averages this one-coordinate tuple by the action on generators and inverse deck pullback. For a linear generator action the tuple is equivariant by `LinearAction.compatible_average`.

For $m\ge N+n$ the exponent on the opposite chart is positive since $d_l\ge 1$. The initial pair is a homogeneous expression of degree $md_l$ by multiplication and padding. Its jets of lengths $d\le N$ and $1$ vanish. Both properties pass through the average since the matrix only mixes generators of the same degree, the bounded section spaces are deck stable, and jet evaluation commutes with the deck group. On the true chart each deck element fixes the parameter, so increasing $N$ by one multiplies the whole column on this chart by $t_{\rm true}$.

`variation_independent` concerns the values at a geometric point with $t_{\rm true}\ne0$, assuming $[K:k]>1$. Write $A_\xi$ for the action matrix. Given a relation with row coefficients $w_p$, fix the input coordinate $l$. Cancel the nonzero common factor $t_{\rm true}^N/n$ in the evaluations of the average. Interchanging the sums gives a relation on the inverse deck translates of all $R_{ij}$, with weights $c_\xi=\sum_p w_p(A_\xi)_{pl}$. By `traceRoot_separates` the weight $c_1$ vanishes. Since $A_1$ is the identity, this says $w_l=0$ for every $l$. This proves independence even where one of the root coordinates vanishes.
