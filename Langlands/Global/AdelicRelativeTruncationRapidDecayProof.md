# Relatively truncated automorphic forms are rapidly decreasing on Siegel sets

Module `Langlands.Global.AdelicRelativeTruncationRapidDecayProof` proves
`relativeTruncationRapidDecay : RelativeTruncationRapidDecayStatement`, the
statement of the module `Langlands.Global.AdelicRelativeTruncationRapidDecayStatement`,
with every hypothesis as stated there. For a standard parabolic \(R\) with
simple roots \(\Delta_0^R=SR\), an automorphic form \(\phi\) on
\(R(F)U_R(\mathbb A)\backslash G(\mathbb A)\), and \(T\) beyond a threshold
\(c_0\) chosen before \(R\) and \(\phi\), it gives an exponent \(r\) and, for
every \(n\), a constant \(B\) with

\[
|\Lambda^{T,R}\phi(x)|\le B\,\|x\|^{r}\exp\Bigl(-n\sum_{\beta\in SR}\beta(H_0(x))\Bigr)
\]

on every Siegel set \(S^R(T_1,\omega)\) with compact subgroup \(K\).

The proof follows the outline on the page of the statement module, with two
changes: the dependence on the central and compact variables is handled by
finite-dimensional spans of translates instead of an explicit
polynomial-exponential expansion, and the central variable is controlled
through the height of its image in \(G(\mathbb A)\).

## Auxiliary estimates

`exists_exp_sum_eval_height_le` bounds the exponential of a finite sum of
root evaluations by a power of the matrix height: for a finite set \(S\) of
characters of the maximal split torus there are \(A>0\) and \(d\ge 0\) with
\(\exp\sum_{\beta\in S}\beta(H_0(g))\le A\,\|g\|_\rho^{\,d}\) for all
\(g\). Each \(\beta\) is lifted to a real character of the minimal standard
parabolic, so that the sum is the pairing of one real character with the
Iwasawa height. `IsIwasawaCompact.exists_norm_heightPower_le_adelicHeight`
gives the bound for this pairing. The private lemma
`parameterRealPart_realToComplex` identifies the real part of the
complexified character.

The private lemma `div_rpow_neg_le_exp` is a real inequality. If
\(H\ge 1\) and \(e^{s}\le AH^{d}\), then with \(m=\lceil nd\rceil\),
\((H/\kappa)^{-m}\le \kappa^{m}A^{n}e^{-ns}\).

`StandardParabolicFamily.exists_centralPositive_heightAtLeastOne_le` bounds
the height of a positive central point \(z\) of a standard Levi \(M_J\). It
applies when \(j(zn_1)=g\,x\,k^{-1}\) with \(n_1\) of norm one, \(g\) in a fixed
compact set \(\Omega\) and \(k\) in a fixed compact subgroup. Then
\(\|j(z)\|_{\ge 1}\le C\,\|x\|^{d}\), where \(\|x\|\) is `adelicSourceNorm`.
The height of \(z\) is bounded by a power of the height of \(zn_1\)
(`exists_adelicHeight_positivePointMap_le` on \(M_J\)). Submultiplicativity
of the matrix height, the bounds on the compact sets, and the identity
height \(=\kappa\cdot\)source norm with \(\kappa=N^{[F:\mathbb Q]}\) give the
rest.

## The estimate for one standard parabolic

`StandardParabolicFamily.exists_relativeTruncation_bound` treats one index
\(J\) of the standard parabolic family, assuming that \(K\) is maximal compact,
gives the Iwasawa decomposition for \(P_0\) and for \(P_J\), and that \(\rho\)
is a closed matrix embedding with \(N>0\). It gives a threshold \(c\) such
that the bound above holds for \(R=P_J\) whenever \(\beta(T)>c\) for all
\(\beta\in J\).

The threshold is that of
`StandardParabolicFamily.exists_threshold_centralSlice_bound`
(module `Langlands.Global.AdelicRelativeTruncationSliceBounds`). It is
taken for \(M_J\), the projected compact
\(K_J=\pi(P_J(\mathbb A)\cap K)\) and reflection data for \(M_J\); the
simple roots of \(M_J\) are the roots in \(J\). For \(x\) in the Siegel set:

1. `StandardParabolicFamily.exists_relativeSiegel_decomposition`
   (module `Langlands.Global.AdelicRelativeSiegelDecomposition`) writes
   \(x=u\,j(zy)\,k\) with \(u\in U_J(\mathbb A)\), \(z\) a positive point of the
   split component of \(M_J\), \(y\) a norm-one point of a Siegel set of
   \(M_J\) for \(K_J\), and \(k\in K\). It also gives
   \(j(zn_1)=gxk^{-1}\) with \(g\) in a compact set and \(n_1\) of norm one, and
   \(\beta(H_0(x))=\beta(H_{M_J}(y))\) for \(\beta\in J\).
2. Left invariance under \(U_J(\mathbb A)\)
   (`StandardParabolicFamily.relativeTruncation_outerRadical_mul`) removes
   \(u\). The Levi slice identity
   (`StandardParabolicFamily.relativeTruncation_eq_truncation_leviSlice`)
   turns the relative truncation at \(j(zy)k\) into the truncation on
   \(M_J\), for \(K_J\), of \(v\mapsto\phi(j(v)k)\) at \(zy\). The roots of
   \(J\) vanish on the split component, so this truncation commutes with
   translation by \(z\) (`truncation_rightTranslate_splitCentral`). Since
   \(z\) is central, \(\Lambda^{T,R}\phi(x)\) is the truncation on \(M_J\) of
   \(v\mapsto\phi(j(z)\,j(v)\,k)\) at \(y\).
3. The single-Levi estimate gives \(r_0\ge 0\) independent of \(n\) and, for
   \(m=\lceil nd_2\rceil\), a bound \(B\,\|j(z)\|_{\ge1}^{r_0}\|y\|^{-m}\). The
   exponent \(d_2\) comes from `exists_exp_sum_eval_height_le` on \(M_J\)
   for the set \(SR\).
4. The central height bound gives
   \(\|j(z)\|_{\ge1}^{r_0}\le C^{r_0}\|x\|^{d_1r_0}\). The real inequality,
   applied with \(H\) the height of \(y\), gives
   \(\|y\|^{-m}\le\kappa^{m}A^{n}\exp(-n\sum_{\beta\in SR}\beta(H_{M_J}(y)))\),
   and the root values of \(y\) are those of \(x\).

The exponent is \(r=d_1r_0\), fixed before \(n\).

## The theorem

`relativeTruncationRapidDecay` introduces the data of the statement.

- If \(N=0\), the closed embedding into \(\mathrm{GL}_0\) makes
  \(G(\mathbb A)\) a subsingleton. With \(c_0=0\), \(r=0\) and
  \(B=|\Lambda^{T,R}\phi(1)|\exp(n\sum_\beta\beta(H_0(1)))\), the bound is an
  equality at the only point.
- If \(N>0\), every finite set \(SR\subseteq\Delta_0\) defines the standard
  index `finsetIndex SR` with underlying set \(SR\). The hypothesis that
  \(K\) gives the Iwasawa decomposition for every standard parabolic
  supplies the hypothesis for \(P_{SR}\), and the estimate for one standard
  parabolic gives a threshold \(c(SR)\). The threshold
  \(c_0=\sum_{S\subseteq\Delta_0}|c(S)|\) dominates all of them, and the
  hypothesis \(\alpha(T)>c_0\) for all simple roots \(\alpha\) gives
  \(\beta(T)>c(SR)\) for \(\beta\in SR\).

The proof uses that \(K\) is maximal compact, the Iwasawa decompositions for
\(P_0\) and for every standard parabolic, and the closed embedding \(\rho\).
It does not use the hypothesis that \(K\) is compatible with the positive
torus of every Siegel setup.

## Sources

J. Arthur, *An introduction to the trace formula* (2005), Proposition
13.2(a), printed p. 71 (volume PDF p. 83), proves that \(\Lambda^T\varphi\)
is rapidly decreasing; rapid decrease is defined on printed p. 70 (volume PDF
p. 82), and the relative truncation \(\Lambda^{T,P_1}\) is on printed p. 73
(volume PDF p. 85). The theorem here is the version of Proposition 13.2(a)
for the Levi \(M_R\), written on \(G(\mathbb A)\) with the relative
truncation. The registered volume is
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.

E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), printed p. 312 (volume PDF p. 321), defines the
relative truncation with the sign \((-1)^{\dim\mathfrak a_Q^G}\), and printed
p. 318 (volume PDF p. 327) reduces integrals of relative truncations to
integrals of truncations on the Levi. The Library's
`ArthurTruncation.relativeTruncation` uses Arthur's sign
\((-1)^{\dim\mathfrak a_Q^R}\) from printed p. 73. The two differ by the
factor \((-1)^{\dim\mathfrak a_R^G}\), which does not depend on \(Q\), so the
absolute value bounded here is the same for both conventions. The
registered volume is
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`, SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
