# Descending through the principal grades

The graded decomposition of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9, gives a relation between two matrices of differentials. This module proves the relation using `PrincipalBorelStatement` and `differential_orbit`.

Let $D$ collect the differentials of a family of invariant functions at $f+\sum_i b_i v_i$, with $f$ the lowering vector and $v_i$ of grade zero. Its values are columns over the test algebra $A$. Let $S$ be the $A$-span of the columns $D(c_j)$ for a basis of the principal centralizer. By expanding in that basis, the column for every ground field centralizer vector belongs to $S$.

`span_toral` proves the same membership for every nonnegative principal grade by descending from the vanishing grades above the Coxeter bound. For a vector of grade $n$ use the decomposition $[f,u]+y$, where $y$ belongs to the centralizer and $u$ has grade $n+1$. The infinitesimal orbit relation and skew symmetry give
$$
D([f,u])=\sum_i b_i D([u,v_i]).
$$
Each bracket on the right has grade $n+1$, so its column is already in $S$. This proves membership down to grade zero and hence for every $v_i$.

Choosing coefficients for these columns writes the matrix with columns $D(v_i)$ as the product of the matrix with columns $D(c_j)$ and a coefficient matrix. `det_centralizer` uses multiplicativity of determinants to deduce that a nonzero toral determinant forces a nonzero centralizer determinant. This implication does not require division in $A$.
