# Reduced monomials over a coefficient subalgebra

Let $S$ be a subalgebra of a commutative $k$-algebra $A$ over a field. Given $r$ elements $b_i$ of $A$ and a prime $p$, assume each $b_i^p$ lies in the sum of $S$ and the $k$-span of the $b_j$. The linear map `relativeReducedCombination` forms combinations over $S$ of the monomials in the $b_i$ with each exponent less than $p$.

This extends the argument of `adjoin_eq_span_reducedMonomial` to allow a constant term in $S$. Induct on the total degree of a monomial. If an exponent is at least $p$, replacing the corresponding $p$-th power by the assumed expression lowers the degree in every term. Thus the range of the map is exactly the algebra obtained by adjoining the $b_i$ to $S$. When $S$ is finite dimensional over $k$, the domain has dimension $p^r\dim_k S$. The theorem `finite_relative_adjoin` deduces finiteness and the same upper bound for the dimension of this algebra.
