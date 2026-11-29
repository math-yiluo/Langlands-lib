# Smooth-vector factorization on `G(𝔸_F)`: the proof

In the module `Langlands.Global.AdelicSmoothVectorFactorizationProof`, the theorem
`Langlands.Global.adelicSmoothVectorFactorization` proves
`Langlands.Global.AdelicSmoothVectorFactorizationStatement`, defined in
`Langlands.Global.AdelicSmoothVectorFactorizationStatement`.

## The statement

Let \(G\) be a connected reductive group over a number field \(F\), let
\(A=G(\mathbb A_F)\), \(A_\infty=G(F_\infty)\) and \(A_f=G(\mathbb A_F^\infty)\) be the
actual full, infinite and finite adelic point groups, and give \(A_\infty\) the atlas
`reductiveChartedSpace F G hG`. Let \(dg\) be `Measure.haar` on \(A\). Let \(\pi\) be a
jointly continuous representation of \(A\) on a complex Banach space \(E\), let \(L\) be an
open subgroup of \(A_f\), and let \(v\in E\) be smooth for
\(\pi_\infty=\pi\circ\mathrm{ofInfinite}\) and fixed by \(\pi(\mathrm{ofFinite}(l))\) for
\(l\in L\). Then there are \(n\), vectors \(w_0,\dots,w_{n-1}\) smooth for \(\pi_\infty\),
and full-group test functions \(f_i\) (`AdelicGroupPoints.IsAdelicTestFunction`) such that
\(f_i\) and \(g\mapsto f_i(g)\,\pi(g)w_i\) are integrable for \(dg\) and
\[
v=\sum_i\int_A f_i(g)\,\pi(g)w_i\,dg .
\]

## The proof

Write \(\nu_\infty\) and \(\nu_f\) for `Measure.haar` on \(A_\infty\) and \(A_f\), each with
its Borel structure.

1. **Archimedean factorization.** `InfiniteAdelicGroupPoints.exists_isClosedLinearRealization`
   gives a closed linear realization of \(A_\infty\) in the units of a finite-dimensional real
   algebra. The representation \(\pi_\infty\) is jointly continuous because \(\pi\) is and
   `ofInfinite` is continuous. `Langlands.Archimedean.smoothVectorFactorization`, applied
   with \(\nu_\infty\) and the neighbourhood \(U=A_\infty\) of \(1\), gives smooth vectors
   \(w_i\) and smooth compactly supported kernels \(k_i\) on \(A_\infty\) with
   \[
   v=\sum_i W_i,\qquad W_i=\int_{A_\infty}k_i(a)\,\pi_\infty(a)w_i\,d\nu_\infty(a).
   \]
2. **A normalized finite indicator.** Let \(K=L\cap K_f\), where
   \(K_f\) is `FiniteAdelicGroupPoints.compactOpenSubgroup F G`. It is an open subgroup, hence
   closed, inside the compact \(K_f\), so it is compact. Its mass \(m=\nu_f(K)\) is positive
   (a nonempty open set) and finite (a compact set). Put
   \(\chi=m^{-1}\mathbf 1_K\), built from `cosetIndicator K 1` of
   `Langlands.Analysis.DixmierMalliavin.Product`. It is continuous
   (`continuous_cosetIndicator`, as \(K\) is open), has compact support
   (`hasCompactSupport_cosetIndicator`) and \(\int_{A_f}\chi\,d\nu_f=1\)
   (`integral_indicator_const`).
3. **The Haar scalar.** Let \(e\) be `AdelicGroupPoints.split F G`, the topological group
   isomorphism \(A\cong A_\infty\times A_f\). The factors are second countable (instances
   of `Langlands.Global.AdelicGroupPolish`), so the product of their Borel structures is the
   Borel structure of \(A_\infty\times A_f\) and \(\nu_\infty\otimes\nu_f\) is a left Haar
   measure there. Its image \(\nu'\) under \(e^{-1}\) is a left Haar measure on \(A\). With
   \(c=\) `Measure.haarScalarFactor ν' dg`, `Measure.isMulLeftInvariant_eq_smul` gives
   \(\nu'=c\,dg\).
4. **The kernels.** Let \(\kappa_i=k_i\otimes\chi\) (`tensorCc`), a continuous compactly
   supported function on \(A_\infty\times A_f\), and put
   \[
   f_i(g)=c\,\kappa_i(e(g))=c\,k_i(e(g)_\infty)\,\chi(e(g)_f).
   \]
   Each \(f_i\) is a test function:
   - it is continuous, and has compact support because \(e\) is a homeomorphism;
   - its infinite slice at \(b\in A_f\) is \(a\mapsto c\,k_i(a)\chi(b)\), which is smooth;
     `InfiniteAdelicGroupPoints.reductive_isPlotSmooth_iff_contMDiff` turns this into the
     plot smoothness that `IsAdelicSmoothFunction` requires;
   - since \(e(\mathrm{ofFinite}(l))=(1,l)\), right and left translation by
     \(\mathrm{ofFinite}(l)\), \(l\in K\), only translate the finite argument of \(\chi\),
     which is invariant by `cosetIndicator_mul` and `cosetIndicator_mul_left`. So the open
     subgroup \(K\) serves for both finite levels.

   The functions \(f_i\) and \(g\mapsto f_i(g)\,\pi(g)w_i\) are continuous with compact
   support (the second by joint continuity of \(\pi\)), hence integrable for \(dg\).
5. **Fubini.** For each \(i\),
   \[
   \int_A f_i(g)\,\pi(g)w_i\,dg=\int_A \kappa_i(e(g))\,\pi(g)w_i\,d\nu'(g)
   =\int_{A_\infty\times A_f}\kappa_i(a,b)\,\pi(e^{-1}(a,b))w_i\,d(\nu_\infty\otimes\nu_f).
   \]
   The first equality is \(\nu'=c\,dg\) (`integral_smul_measure`), which absorbs the factor
   \(c\) of \(f_i\); the second is `integral_map_equiv`. The integrand on the product is
   continuous with compact support, so `integral_prod_symm` integrates first over
   \(A_\infty\). Since \(e^{-1}(a,b)=\mathrm{ofFinite}(b)\,\mathrm{ofInfinite}(a)\), the inner
   integral is
   \[
   \int_{A_\infty}k_i(a)\chi(b)\,\pi(\mathrm{ofFinite}(b))\,\pi_\infty(a)w_i\,d\nu_\infty(a)
   =\chi(b)\,\pi(\mathrm{ofFinite}(b))\,W_i ,
   \]
   because the bounded operator \(\pi(\mathrm{ofFinite}(b))\) commutes with the Bochner
   integral (`ContinuousLinearMap.integral_comp_comm`). Hence
   \(\int_A f_i(g)\pi(g)w_i\,dg=\int_{A_f}\chi(b)\,\pi(\mathrm{ofFinite}(b))W_i\,d\nu_f(b)\).
6. **The finite average.** For \(b\in K\subseteq L\) the vector \(v\) is fixed by
   \(\pi(\mathrm{ofFinite}(b))\), and \(\chi(b)=0\) for \(b\notin K\). So
   \(\chi(b)\,\pi(\mathrm{ofFinite}(b))v=\chi(b)\,v\) for all \(b\), and
   \(\int_{A_f}\chi(b)\,\pi(\mathrm{ofFinite}(b))v\,d\nu_f=v\). Writing \(v=\sum_iW_i\)
   inside this integral and using linearity of \(\pi(\mathrm{ofFinite}(b))\) and
   `integral_finsetSum` (each \(b\mapsto\chi(b)\pi(\mathrm{ofFinite}(b))W_i\) is continuous
   with compact support) gives
   \(v=\sum_i\int_{A_f}\chi(b)\,\pi(\mathrm{ofFinite}(b))W_i\,d\nu_f=\sum_i\int_A
   f_i(g)\,\pi(g)w_i\,dg\) by step 5.

## Correspondence with the sources

- Step 1 is J. Dixmier and P. Malliavin, *Factorisations de fonctions et de vecteurs
  indéfiniment différentiables*, Bull. Sci. Math. (2) 102 (1978), Theorem 3.3 (retained
  English translation, PDF pp. 8–9): a smooth vector of a continuous representation of a
  Lie group on a Fréchet space is a finite sum of vectors \(\pi(\varphi)\eta\) with
  \(\varphi\in\mathcal D(G)\) and \(\eta\) smooth. The Library proves its complex Banach
  case for Lie groups with a closed linear realization as
  `Langlands.Archimedean.smoothVectorFactorization`; here it is applied to \(G(F_\infty)\)
  without a support condition. J. R. Getz and H. Hahn, *An Introduction to Automorphic
  Representations*, GTM 300 (2024), state the result as Theorem 4.2.8 (printed p. 110,
  PDF p. 125): the Gårding subspace equals \(V^{\mathrm{sm}}\).
- Steps 2–6 follow the proof of Getz–Hahn, Corollary 9.6.5 (printed p. 264, PDF p. 276).
  There a vector \(\varphi\) of \(L^2_{\mathrm{cusp}}([G])\) fixed by a compact open
  \(K\le G(\mathbb A_F^\infty)\) and smooth for \(G(F_\infty)\) is written as
  \(\sum_iR(f_i)\varphi_i\) with \(f_i\in C_c^\infty(A_G\backslash G(\mathbb A_F))\); the
  source says only that this follows from Theorem 4.2.8. The finite-place step it leaves
  implicit is the one of steps 2 and 6, averaging over \(K\) with its normalized indicator;
  compare the proof of Lemma 9.7.2 (printed p. 265, PDF p. 277), where a vector fixed by a
  compact open \(K\) satisfies \(\pi(\mathbf 1_K)\varphi=\varphi\). The theorem here is the corresponding statement on \(G(\mathbb A_F)\) itself, for any jointly
  continuous Banach representation and any open fixing subgroup \(L\); it intersects \(L\)
  with a compact open subgroup to obtain \(K\). The source leaves the measure normalization
  implicit; the Lean proof makes it explicit through the factor \(c\) comparing the product
  of the infinite and finite Haar measures with the given Haar measure of \(G(\mathbb A_F)\).

## Sources

- `getz-hahn-2024-automorphic-representations`,
  SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
  Theorem 4.2.8, printed p. 110 (PDF p. 125); Corollary 9.6.5 and its proof, printed
  p. 264 (PDF p. 276); proof of Lemma 9.7.2, printed p. 265 (PDF p. 277).
- `dixmier-malliavin-1978-factorisations`, retained English translation,
  SHA-256 `b9ae377268ddfe90468dfcf21d08ee57df6a40496ba3c57276795a8ebbf5f07f`.
  Theorem 3.3 and its proof, PDF pp. 8–9.
