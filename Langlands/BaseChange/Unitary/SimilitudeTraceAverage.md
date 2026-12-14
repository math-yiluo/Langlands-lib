# Averaging translated traces

For a trace-class operator $T$, `TraceExpansion` gives a single countable family of pairs $a_i,b_i$ such that

$$\operatorname{tr}(LT)=\sum_i\langle b_i,L a_i\rangle,\qquad
\sum_i\|a_i\|\,\|b_i\|<\infty$$

for every bounded postcomposition $L$. This is a version of the Hilbert–Schmidt expansion in `exists_traceClass_expansion` with the postcomposition left variable. Factor $T=BC$ by `traceClassFactorization` and take $a_i=B e_i$, $b_i=C^* e_i$ for a Hilbert basis restricted to the support of $B e_i$. The two square sums are finite and `hilbertSchmidtProductTrace` exchanges the factors in the trace.

For a strongly continuous family of linear isometries, the bound is uniform. `continuous_translatedTrace` uses uniform convergence to prove continuity. `integral_translatedTrace` multiplies by a compactly supported continuous weight. The sum of the integrals of the norms is bounded by the same series times the integral of the absolute weight. Interchanging integral and sum and integrating each matrix coefficient gives the trace after postcomposition by the strong average. These results allow scalar character averaging in the archimedean comparison.
