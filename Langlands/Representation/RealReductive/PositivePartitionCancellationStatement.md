# Cancellation of a partition series on a positive cone

Let $E$ be a finite-dimensional real normed space with additive Haar measure. Take a finite set $S$ of complex-valued real linear forms and a linear map $T:E\to E$. Suppose the forms $\alpha\circ T$ are purely imaginary and there is a single $H$ with $\operatorname{Im}\alpha(TH)>0$ for every $\alpha\in S$. Write $p_S(\beta)$ for the number of multisets of elements of $S$ with sum $\beta$. The sum is taken before composing with $T$.

`PositivePartitionCancellationStatement` asserts that for every smooth compactly supported complex test $f$,

$$
\sum_\beta p_S(\beta)\int_E f(X)\prod_{\alpha\in S}(1-e^{\alpha(TX)}) e^{\beta(TX)}\,dX
=\int_E f(X)\,dX
$$

with absolute summability of the integrated terms. This is the distributional geometric-series calculation underlying Wallach, *Real Reductive Groups I* (1988), §8.7.2, printed pp. 323–325, in the passage from (7) to (8). The formulation isolates the partition calculation for arbitrary forms in a positive cone. In the compact Cartan application the forms are positive noncompact roots and $T$ implements a Weyl substitution.

Positivity bounds the number of entries of a partition by its height divided by the least generator height when $S$ is nonempty. The number of multisets of fixed length grows at most polynomially. Integration by parts in the direction $H$ gives decay to any polynomial order against the test. This allows the factor for each $\alpha$ to cancel all partitions containing $\alpha$ by insertion of a single copy. Only the empty partition remains. In particular no pointwise geometric series on the unit circle is required.
