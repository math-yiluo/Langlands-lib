# The archimedean Jacquet integral of a cuspidal pair from the local integrals

## Statement

`Langlands.Global.CuspidalPairEisensteinArchimedeanJacquetLocalReductionStatement` is the implication
\[
\texttt{ArchimedeanTwoBlockJacquetStatement}\ \Longrightarrow\
\texttt{CuspidalPairEisensteinArchimedeanJacquetStatement}.
\]
Its hypothesis is the conjunction of the real and the complex local two-block statements of
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md).
At one real or complex place, for exact Whittaker models of standard modules of arbitrary
rank-correct parameters, a nontrivial additive character \(\psi_a\) and an arbitrary point
\(s_0\), they give an induced section whose local Jacquet integral converges on a right
half-plane. There it equals a meromorphic function analytic and nonzero at \(s_0\). The
conclusion is the published global statement of
[CuspidalPairEisensteinArchimedeanJacquetStatement](CuspidalPairEisensteinArchimedeanJacquetStatement.md)
for two actual cuspidal realizations, a standard additive character, any finite set \(S\) of
finite places with nonzero Whittaker spaces, and \(\operatorname{Re}s_0=0\).

`cuspidalPairEisensteinArchimedeanJacquetLocalReduction` proves the implication. The module states
no other proposition.

Provenance: derived. The implication is the passage from the local archimedean integrals to the
archimedean component of the global integral. Shahidi makes this passage in the proof of
Theorem 5.1 of *On certain L-functions*, Amer. J. Math. 103 (1981), pp. 351–352 (PDF
pp. 56–57). For a factorizable section \(\phi=\otimes_v\phi_v\), the Fourier coefficient of the
Eisenstein series is there the product \(\prod_v W_v(g_v)\) of local Whittaker functions. At an
archimedean place the local component converges absolutely for \(\operatorname{Re}s\) large and
coincides there with the local Whittaker functional of Proposition 3.2. It continues
analytically, and \(\phi_v\) can be chosen with \(W_v(e_v)\neq0\). In Lean this passage is
formulated with the Library's actual Whittaker spaces, `IsInducedSection`, `jacquetIntegrand`
and `archimedeanOpenCellHaar`. The product over the archimedean places is taken here directly:
the section is a product of local sections, the integrand a product of local integrands, and
the archimedean Haar measure a positive multiple of the product of local Haar measures.

## Proof

Fix the data of the conclusion: realizations `T` and `T'`, the character `ψ`, the set `S` with
\(W=\) `whittakerSpace T ψ hψ S` and \(W'=\) `whittakerSpace (dualRealization T') ψ hψ S`
nonzero, and \(s_0\). The hypothesis \(\operatorname{Re}s_0=0\) and the unitarity of the central
characters are not used.

1. *Local parameters.* `CuspidalPairFunctionalEquation.exists_isRealAdditiveComponent` and
   `exists_isComplexAdditiveComponent` give additive components \(a_v\), \(a_w\) of
   `CuspidalPairEisensteinLocalNumerator.unitaryCharacter ψ hψ`; that character is trivial on
   \(F\) by `unitaryCharacter_diagonal`. `cuspidalArchimedeanParameterExistence` gives
   standard-module parameters of `T` and of `dualRealization T'` at every real and complex
   place. Their ranks are \(r+1\) and \(t+1\), the first clause of `HasRealPlaceParameter` and
   `HasComplexPlaceParameter`.
2. *Local sections.* The hypothesis is applied at each place to the two parameters there,
   the component \(a_v\) or \(a_w\), and \(s_0\). This gives local sections \(f_v\), \(f_w\),
   meromorphic functions \(c_v\), \(c_w\) analytic and nonzero at \(s_0\), and thresholds
   \(\sigma_v\), \(\sigma_w\).
3. *Global section.* By `exists_whittakerSpace_placeProduct` of
   [CuspidalPairEisensteinArchimedeanJacquetComparison](CuspidalPairEisensteinArchimedeanJacquetComparison.md),
   applied to `T` and to `dualRealization T'`, products over the places of elements of the
   local models lie in \(W\) and in \(W'\). With this, `isInducedSection_placeProduct` of
   [CuspidalPairEisensteinArchimedeanJacquetProductSection](CuspidalPairEisensteinArchimedeanJacquetProductSection.md)
   gives \(f\) with `IsInducedSection (leviWhittakerSpace W W') f` and underlying function
   `placeProduct (r + t + 2) fR fC`.
4. *Continuation.* `exists_integral_components` of
   [CuspidalPairEisensteinArchimedeanJacquetMeasure](CuspidalPairEisensteinArchimedeanJacquetMeasure.md)
   gives \(\kappa>0\). The global function is
   \(c(s)=\kappa\prod_v c_v(s)\prod_w c_w(s)\). It is meromorphic on \(\mathbb C\)
   (`MeromorphicOn.fun_prod`, `MeromorphicOn.fun_mul`), analytic at \(s_0\)
   (`Finset.analyticAt_fun_prod`), and nonzero at \(s_0\) as a product of nonzero factors.
5. *Convergence and equality.* Put
   \(\sigma=\sum_v|\sigma_v|+\sum_w|\sigma_w|\), so that \(\operatorname{Re}s>\sigma\) implies
   \(\operatorname{Re}s>\sigma_v\) and \(\operatorname{Re}s>\sigma_w\) for every place
   (`le_sum_abs`). By `jacquetIntegrand_placeProduct` of
   [CuspidalPairEisensteinArchimedeanJacquetPlaces](CuspidalPairEisensteinArchimedeanJacquetPlaces.md),
   the global integrand of \(f\) at \(X\) is the product of the local integrands at the
   components \(X_v\), \(X_w\). For \(\operatorname{Re}s>\sigma\) these are integrable.
   `exists_integral_components` then gives the integrability of the global integrand for
   `archimedeanOpenCellHaar F r t` and the value
   \(\kappa\prod_v\int J_v\prod_w\int J_w=\kappa\prod_v c_v(s)\prod_w c_w(s)=c(s)\).
