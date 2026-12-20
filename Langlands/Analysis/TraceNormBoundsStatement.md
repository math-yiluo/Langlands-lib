# Trace estimates for spectral expansions

`Langlands.Analysis.OperatorIdeals.TraceNormBoundsStatement` states three inequalities. Let
$E,F$ be complete complex inner product spaces, $b,c$ Hilbert bases of $E,F$ respectively,
and $A$ a bounded endomorphism of $E$. Write $N_b(A)$ for `traceNormIn b A`, the sum
of the real diagonal entries of the positive **left** modulus $\sqrt{AA^*}$. For trace-class
$A$, `traceNormBasisIndependence` identifies this sum in any two bases and `operatorTraceBasis`
gives absolute summability of the diagonal of $A$ itself.

1. For trace-class $A$,
   $$|\operatorname{tr}A|\le\sum_i|\langle b_i,A b_i\rangle|\le N_b(A).$$
2. For the same $A$ and bounded maps $B:E\to F$, $C:F\to E$, the operator $BAC$ is trace
   class on $F$ and $N_c(BAC)\le\|B\|N_b(A)\|C\|$. Taking $B$ to be an orthogonal
   projection with codomain a closed subspace and $C$ its inclusion gives the compression
   estimate. Right composition on $E$ uses $B=1$.
3. If $A$ is the operator norm sum of a family of finite-rank operators $T_j$ and
   $\sum_j \operatorname{rank}(T_j)\|T_j\|$ is summable, then $A$ is trace class and
   $$N_b(A)\le\sum_j\operatorname{rank}(T_j)\|T_j\|.$$
   `HasSum` takes the limit over finite partial sums. The rank is the complex dimension of
   the range. The statement allows arbitrary index sets and requires no mutual orthogonality.

These are internal quantitative versions of the estimates needed alongside
`OperatorTraceBasisStatement`, `TraceClassIdealStatement` and `TraceClassFiniteRankSeriesStatement`.
One route to the first two bounds factors $A$ through two copies of $(AA^*)^{1/4}$ and
uses Cauchy–Schwarz on Hilbert–Schmidt sums. To bound the trace norm by testing a diagonal,
write the left modulus of the operator being estimated as that operator times a contraction,
as in `TraceClassFiniteRankSeries`. For the third bound the finite partial sum estimate in
`traceClassFiniteRankSeries` already has the proposed right side.

The application is the reduction to (11.2) in W. Müller and S. Wakatsuki, *On the absolute
convergence of the spectral side of the twisted trace formula*, v3, §11, printed pp. 15–16
(`muller-wakatsuki-2607-18870-v3`, SHA-256
`4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`). There a bounded
integrated action follows a unitary factor on its left in the product $U\rho(f)$, and the
trace-class factor multiplies this product on the left. The finite-rank terms come from
discrete and compact types at fixed level. The absolute diagonal estimate also allows a
trace-norm majorant to control integrals of basis coefficients. This module states the
operator inequalities only. The identification of these factors, convergence of the
spectral majorant and integration are separate arguments.
