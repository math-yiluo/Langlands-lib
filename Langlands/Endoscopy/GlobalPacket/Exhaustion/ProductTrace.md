# Traces of restricted products with finite rank local factors

`ProductTraceStatement` is an internal step for the tensor tests in the Arthur and Mok comparisons (Arthur, Theorem 1.5.2 and (1.5.3)–(1.5.5), pp. 45–46, and Mok, Theorem 2.5.2 and (2.5.1)–(2.5.8), pp. 34–35). It converts a factorization of elementary matrix coefficients into a trace identity and supplies a separate vanishing criterion.

Fix a Hilbert restricted product `R` of `UnitaryFactors`, a bounded operator $B$ on it and bounded local operators $L_i$. The hypothesis `R.Factors B L` means that for each pair of elementary tensors and any prescribed finite set there exists a larger finite set containing all deviations from the reference vectors on which the elementary coefficient of $B$ equals the product of the local coefficients of $L_i$.

If one local operator vanishes, then $B=0$. If all factors in a finite set $T$ have finite-dimensional range and every factor outside $T$ is the orthogonal projection onto its unit reference vector, then $B$ is trace class and
$$
\operatorname{tr}(B)=\prod_{i\in T}\operatorname{tr}(L_i).
$$
The coefficient hypothesis leaves measure normalization and the realization of these factors by specific Hecke tests to the application.
