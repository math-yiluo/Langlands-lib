# Exchanging the complex components of two Jacquet integrals

Over a totally imaginary number field \(K\), let `D`, `hA`, `j` (with `hsec`), \(\sigma\) and a
family `xb` with `D.coverMap xb = σ(w₀)⁻¹` be as in `KPComplexJacquetIntegrandSplit`. Let \(f\) and
\(f'\) be two functions on the cover that factor with the same function \(G\) on
`kpFiniteAdelicCover D` and with complex components \(F\) and \(F'\)
(`IsKPComplexSectionFactorization D j f G F` and `… f' G F'`).

For a Haar measure \(\mu\) on \(\mathbb A_K\) (Borel \(\sigma\)-algebra) and any function \(c\)
of the coordinates \(Y\), put
\[
R(F) = \texttt{kpPlaceSetSplitIntegral}\ \mu\ S_\infty\ (\texttt{kpArchimedeanJacquetFactor}\ j\ x_b\ F\ \nu\ \psi)\ c
= \int \texttt{kpArchimedeanJacquetFactor}(F)(1_\infty Y)\, c(Y - 1_\infty Y)\, dY ,
\]
with the product measure `Measure.pi fun _ => μ` on the coordinates. The module proves
`kpJacquetIntegral_mul_kpPlaceSetSplitIntegral_comm`:
\[
J(f_\nu) \cdot R(F') = R(F) \cdot J(f'_\nu),
\]
where \(J\) is `kpJacquetIntegral … μ ψ (flatBorelFamily p f ν) 1` for the canonical unipotent
lift family `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, for every \(\nu\), every
character \(\psi\) of \(\mathbb A_K\) and every \(c\). No integrability is assumed: a Bochner
integral of a non-integrable function is \(0\) and the identity holds as stated.

This is the step by which Kazhdan and Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984),
§II.2, pp. 121–122, factor the archimedean Whittaker functions out of \(\Psi(\omega, f)\) for
\(f = f_{\mathrm f} \otimes \bigotimes_{v\mid\infty} f_v\): taking for \(c\) the indicator of the
coordinates integral at every finite place, `KPComplexArchimedeanSplitIntegral` computes \(R(F)\)
as a constant times the product of the local Jacquet integrals, so that the identity compares
\(J(f_\nu)\) with the product of the local integrals of \(F\) without computing the measure of the
finite part. It is an internal step, not a literature statement.

## Proof

Let \(P(Y) = 1_\infty \cdot Y\), a continuous additive idempotent endomorphism of the coordinate
space (`kpPlaceSetIdempotent_mul_self`). By `kpJacquetIntegrand_one_eq_mul` the integrands of
\(J(f_\nu)\) and \(J(f'_\nu)\) are \(a(PY)\, b(Y - PY)\) and \(a'(PY)\, b(Y - PY)\), with
\(a = \texttt{kpArchimedeanJacquetFactor}(F)\), \(a' = \texttt{kpArchimedeanJacquetFactor}(F')\) and
the same \(b = \texttt{kpFiniteJacquetFactor}(G)\). The exchange lemma
`Langlands.Covering.integral_projection_mul_integral_projection_swap`, applied to the additive Haar
measure `Measure.pi fun _ => μ` on the (locally compact, second countable) coordinate space, gives
\[
\Bigl(\int a(PY)\,b(Y-PY)\Bigr)\Bigl(\int a'(PY)\,c(Y-PY)\Bigr) =
\Bigl(\int a(PY)\,c(Y-PY)\Bigr)\Bigl(\int a'(PY)\,b(Y-PY)\Bigr),
\]
which is the identity.
