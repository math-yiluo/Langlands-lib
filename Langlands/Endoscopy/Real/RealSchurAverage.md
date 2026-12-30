# A conjugation integral for products of traces

Use the square integrability, irreducibility, unitarity and measure invariance hypotheses of [Hilbert space Schur orthogonality](RealHilbertSchur.md). For two trace class operators $A,B$, `conjugateTrace_integral` gives absolute convergence and the formula

$$
\int\operatorname{tr}\bigl(\pi(g^{-1})B\pi(g)A\bigr)\,d\mu(g)
= c\operatorname{tr}(A)\operatorname{tr}(B),
$$

where $c$ is `schurFactor` evaluated at any nonzero reference vector.

Take [simultaneous expansions](RealTraceExpansion.md) $(x_i,z_i)$ for $A$ and $(y_j,w_j)$ for $B$. Expanding the trace first and then the vector pairing expresses the integrand as a double sum of

$$
\overline{\langle y_j,\pi(g)z_i\rangle}\langle w_j,\pi(g)x_i\rangle.
$$

Unitarity bounds the absolute value by the product of the four vector norms. These bounds are summable over the pairs of indices. For the interchange of integration and summation use the corresponding bound for the integrals of the absolute values, with the additional factor $|c|$, from `integral_norm_product_le`. Schur orthogonality evaluates each integral as $c\langle w_j,y_j\rangle\langle z_i,x_i\rangle$. Summing recovers the two traces.
