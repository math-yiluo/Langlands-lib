# Uniform range of integrated restricted product operators

`UniformRangeStatement` supplies an internal finite-dimensional bound for passing from separated tests to joint tests in the packet comparisons of Arthur (Theorem 1.5.2 and (1.5.3)–(1.5.5), pp. 45–46) and Mok (Theorem 2.5.2 and (2.5.1)–(2.5.8), pp. 34–35).

Fix a Hilbert restricted product $R$ of unitary factors, a finite set $T$ of indices and local subspaces $M_i$ finite-dimensional for $i\in T$. There exists a finite-dimensional subspace $K$ of the product space with the following property.

Let $A$ be a complex vector space with a topology, $D$ a continuous linear map from $A$ into the bounded operators on the product space with their operator norm, and $W\subset A$. For each $b\in W$ assume the elementary coefficients of $D(b)$ factor in the sense of `UnitaryFactors.Product.Factors` with some local operators $L_i$. For $i\in T$ require the range of $L_i$ to lie in $M_i$. For $i\notin T$ allow either zero or the orthogonal projection onto the reference line. Then the range of $D(b)$ lies in $K$ for every $b$ in the closure of the linear span of $W$.

In the intended application the $M_i$ arise from fixed bounds on compact types and a fixed finite test. This lemma assumes those local finite-dimensional bounds.
