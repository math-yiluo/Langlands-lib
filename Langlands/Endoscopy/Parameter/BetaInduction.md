# Induction for the signed gamma product

AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Proposition 4.5.2, pp. 94–97, compares two actions after replacing a summand by its Deligne diagonal. This module isolates the analytic induction over nonarchimedean local extensions. For an indexed family $X$ of GL parameters let $W(X)$ be the family of infinitesimal Weil parameters. Given any natural-valued statistic $R$ of this family, `betaProduct` is

$$B(X,z)=(-1)^{R(W(X))}\,\mathrm{pairProduct}(X,z).$$

The intended statistic counts conjugate-dual pairs in the decomposition on pp. 80–81. Its construction is separate from this induction. For tempered families the pair product is one as a punctured germ, so `betaProduct_tempered` gives an analytic extension with the sign as its value at zero. For $Y=X[k\mapsto X_k^D]$, the infinitesimal parameters agree componentwise. Hence `betaProduct_diagonalAt` gives $B(Y)=B(X)T(X,k)$ on a punctured neighborhood of zero, where $T$ is `transitionProduct` from `DiagonalTransition`.

`betaProduct_of_comparison` takes a predicate $P$ on families of the given dimensions and a scalar function $\beta$ nonzero on $P$. It assumes the sign formula for $\beta$ on tempered families in $P$. For each other family $X$ in $P$ it requires one non-tempered index $k$ for which $Y$ remains in $P$ and $T(X,k)$ extends analytically to $\beta(Y)/\beta(X)$ at zero. This last input uses the comparison on p. 96 in a form factored over the remaining summands. The theorem leaves the representation-theoretic comparison, its factorization, and the tempered sign computation as hypotheses.

For every $X$ in $P$ the conclusion is that $B(X)$ extends analytically to $\beta(X)$ at zero. The proof inducts on a finite set containing all non-tempered indices. In the step it erases $k$ since the new summand is tempered. It divides the extension for $Y$ by the extension of $T(X,k)$, which is nonzero at zero and hence nearby. Cancellation on the punctured neighborhood identifies this quotient with $B(X)$.
