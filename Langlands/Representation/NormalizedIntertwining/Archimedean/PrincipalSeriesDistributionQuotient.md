# Irreducible admissible blocks as distributional quotients of principal series

Lean module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotient`.

Write \(G=\mathrm{GL}_n(F)\) and \(K=\mathrm{O}(n)\) for \(F=\mathbb R\) or
\(K=\mathrm{U}(n)\) for \(F=\mathbb C\). The Lean field parameter is `RCLike F`, and
`unitaryCompact F n` is the subgroup \(K\). The Lie algebra \(\mathfrak g=\mathfrak{gl}_n(F)\)
is taken over \(\mathbb R\). The right translation \(R(g)f(x)=f(xg)\) is
`Whittaker.rightTranslation`, and the derivative \(R(X)f(x)\) differentiates
\(t\mapsto f(x\exp(tX))\) at \(0\).

A `Block F n` is a complex vector space of smooth functions on \(G\) stable under right
translations and right derivatives. Each function has moderate growth, meaning that its
absolute value is bounded by a constant times a power of
\(H(g)=\max(1,\lVert g\rVert,\lVert g^{-1}\rVert)\) for the operator norm. A function is
\(K\)-finite if its right \(K\)-translates span a finite-dimensional space.
`Block.KFinite` is the space of these functions in a block, with the induced actions of
\(K\) and \(\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak g\).
`Block.IsIrreducibleAdmissible` requires that this module be nonzero and irreducible, with
finite multiplicity for each irreducible continuous representation of \(K\).

## `distributionTransform`

For \(r\in\mathbb N\), let \(D_j\) be a word in \(\mathfrak g\), \(c_j\in\mathbb C\), and
\(\nu_j\) a positive measure for the supplied measurable space on \(K\), for \(0\le j<r\).
For \(f:G\to\mathbb C\), the transform is

\[
  \operatorname{distributionTransform}(F,D,c,\nu,f)(g)
    = \sum_{j=0}^{r-1} c_j\int_K (R(D_j)R(g)f)(k)\,d\nu_j(k).
\]

For \(D_j=[X_1,\ldots,X_l]\), `iteratedRightDerivative` gives
\(R(D_j)=R(X_1)\cdots R(X_l)\). The empty word acts as the identity. The definition uses
Lean's Bochner integral. For smooth \(f\) and finite Borel measures \(\nu_j\), the integrands
are continuous on the compact group and integrable. If every letter is in \(\mathfrak k\),
the Lie algebra of \(K\), then \(k\exp(tX)\in K\) for each letter \(X\). The formula applies a
fixed finite-order distribution on \(K\) to \((R(g)f)|_K\). Right translation commutes with the
transform by the identity \(R(g)R(h)=R(gh)\).

## `PrincipalSeriesDistributionQuotientFor`

For each \(n\in\mathbb N\) and each irreducible admissible block \(\pi\) of \(G\), there are
continuous functions \(\chi_i:F^\times\to\mathbb C\) for \(i\in\mathbb N\) with
\(\chi_i(1)=1\) and \(\chi_i(ab)=\chi_i(a)\chi_i(b)\) for all \(a,b\in F^\times\). These
identities give \(\chi_i(a)\chi_i(a^{-1})=1\), so the functions are characters into
\(\mathbb C^\times\). Only the first \(n\) enter `principalSeries F n χ`, the smooth
normalized induction of their product from the upper triangular Borel \(B\). Its functions
satisfy \(f(tug)=\delta_B(t)^{1/2}\prod_{i<n}\chi_i(t_i)f(g)\) for
\(t=\operatorname{diag}(t_i)\) and \(u\) upper unipotent, with
\(\delta_B(t)=|\det_{\mathbb R}(\operatorname{Ad}(t)|_{\mathfrak n})|\) on the real unipotent
Lie algebra \(\mathfrak n\).

There also exist \(r,D,c,\nu\) as in the definition, with all \(\nu_j\) finite on the Borel
σ-algebra of \(K\), and with \(X^*=-X\) for every letter \(X\) of each \(D_j\).
Here \(X^*\) is conjugate transpose, so these are precisely the real directions in
\(\mathfrak k\). With one fixed choice of these data, the transform sends every function in
`kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n)` into `π.KFinite`. Each function
in `π.KFinite` is the transform of some function in that same \(K\)-finite principal series.

### Derivation

1. Let \(V=\pi.K_{\mathrm{fin}}\). The actions on smooth functions make \(V\) a
   \((\mathfrak g_{\mathbb C},K)\)-module. Irreducibility implies finite generation over
   \(U(\mathfrak g_{\mathbb C})\) by the finite-dimensional \(K\)-span of any nonzero vector.
   The \(K\)-finite contragredient \(V^\vee\) is the sum of the duals of the finite-dimensional
   isotypic components, with the dual actions. This duality is exact and biduality recovers
   \(V\), by finite-dimensional duality on those components. Casselman's subrepresentation
   theorem places \(V^\vee\) in the \(K\)-finite induction from an irreducible representation of
   the minimal Levi. For \(\mathrm{GL}_n(F)\) this Levi is the diagonal torus, so its
   representation is a character. Inversion of the group argument changes Wallach's right
   covariance and left action to left covariance and right translation. The pairing of
   normalized inductions with inverse characters is the integral of the product on \(K\).
   Their two modulus half-powers give the density on \(B\backslash G\). Taking \(K\)-finite
   duals gives a surjection \(T:\operatorname{PS}(\chi)_{K\text{-fin}}\twoheadrightarrow V\).
   See Wallach (1979), §§1.2–1.3, §§4.7–4.8 and Theorem 4.18, printed pp. 71, 76–78,
   `wallach-1979-representations-reductive-lie-groups`, SHA-256
   `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
   See also Casselman (1989), §2, p. 394 for the \(K\)-finite contragredient and §4,
   pp. 401–404 for the induced model and pairing, `casselman-1989-canonical-extensions`,
   SHA-256 `3617eaddaecf238b98152ce8eb7f52811a931b5a9dda6b33a1012c026f802f5a`.
   [Canonical extensions of Harish-Chandra modules to representations of G](https://doi.org/10.4153/CJM-1989-019-5)

2. The center \(Z(\mathfrak g_{\mathbb C})\) commutes with \(K\) for these groups and
   preserves the finite-dimensional \(K\)-isotypic spaces of \(V\). Hence each \(v\in V\) is
   \(Z(\mathfrak g_{\mathbb C})\)-finite as well as right \(K\)-finite. Harish-Chandra's
   reproducing convolution lemma writes \(v=v*\alpha\) with \(\alpha\in C_c^\infty(G)\).
   The theorem applies on the identity component by polar decomposition. For real \(G\),
   apply its vector-valued version to the restrictions on both components, pulled back by
   fixed left translations, to use one kernel on the identity component. The right
   derivatives of the convolution differentiate \(\alpha\), and submultiplicativity of \(H\)
   over the kernel's compact support preserves the growth exponent of \(v\) for all of its
   derivatives. Taking a common exponent for a basis of a finite-dimensional generating
   \(K\)-space puts all of \(V\) in one weighted space of smooth functions. See Harish-Chandra
   (1966), *Discrete series for semisimple Lie groups II*, §7 and §8, Theorem 1, printed
   pp. 15, 18–19, `harish-chandra-1966-discrete-series-ii`, SHA-256
   `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`.
   [Discrete series for semisimple Lie groups II, Theorem 1](https://doi.org/10.1007/BF02392813)

3. The weighted smooth space for a fixed growth exponent \(m\) is a smooth Fréchet
   representation of moderate growth under right translation, with seminorms
   \(v\mapsto\sup_x H(x)^{-m}|R(D)v(x)|\) for differential monomials \(D\), including the
   identity. Evaluation at \(1\) is continuous for the seminorm with \(D=1\).
   See Casselman (1989), §8, p. 424, `casselman-1989-canonical-extensions`.
   Bernstein–Krötz identify the smooth compact picture of the minimal principal series with
   the smooth vectors of its Hilbert realization in §8, pp. 34–35. Their Theorem 10.6 and
   Proposition 11.2 give the Casselman–Wallach globalization and the lifting of
   \((\mathfrak g_{\mathbb C},K)\)-maps into smooth \(\mathcal S(G)\)-representations.
   Thus \(T\), followed by the inclusion of \(V\) into the weighted space, extends to a
   continuous \(G\)-map \(T^\infty\) on the smooth principal series. Define
   \(\Lambda(f)=T^\infty(f)(1)\). For \(K\)-finite \(f\), equivariance gives
   \(T(f)(g)=\Lambda(R(g)f)\). See Bernstein–Krötz (arXiv v3), Proposition 2.20, pp. 12–13,
   §8, pp. 34–35, Theorem 10.6, p. 45, and Proposition 11.2, pp. 46–47,
   `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`, SHA-256
   `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`.
   [Smooth Fréchet globalizations of Harish-Chandra modules](https://arxiv.org/abs/0812.1684v3)

4. Restriction identifies the smooth principal series with the closed subspace of
   \(C^\infty(K)\) given by left \(B\cap K\)-covariance, using \(G=BK\). Hahn–Banach extends
   \(\Lambda\) to a distribution on \(K\). Schwartz's local finite-order description uses
   derivatives of continuous densities. On the compact Lie group \(K\), the left-invariant
   fields \(R(X)\) for a basis of \(\mathfrak k\) give a global frame. Continuity bounds
   \(\Lambda\) by a constant times the maximum sup norm of derivatives in the frame up to
   some finite order. Embed a test function by those derivatives into a finite product of
   \(C(K)\). Hahn–Banach and Riesz representation give a finite complex measure for each
   derivative in that product. The positive and negative parts of their real and imaginary
   parts give the finite positive measures and complex coefficients in the formula. Thus the
   transform agrees with \(T\) on the \(K\)-finite functions and has the asserted image.
   See Schwartz (1947–1948), *Théorie des distributions et transformation de Fourier*,
   Part I, item 3°, p. 8, `schwartz-1948-distributions-fourier`, SHA-256
   `c259ee0a58c611853f515340768baef3329cb496476d41b5c5f410c8baf26fe7`.
   [Théorie des distributions et transformation de Fourier](https://www.numdam.org/item/AUG_1947-1948__23__7_0/)

For \(n=0\), the group and its compact subgroup are trivial. The empty derivative word and
point mass at \(1\) give the identity transform on the one-dimensional principal series,
which is the space of functions of the nonzero block.

## `PrincipalSeriesDistributionQuotient`

This proposition is the conjunction of `PrincipalSeriesDistributionQuotientFor ℝ` and
`PrincipalSeriesDistributionQuotientFor ℂ`.

## `UnnormalizedPresentationReduction`

For each \(F\) with `RCLike F`, a measurable space on \(F\), and `BorelSpace F` identifying
it with the Borel σ-algebra, the proposition states the implication

\[
 \operatorname{PrincipalSeriesDistributionQuotientFor}(F)
    \;\Longrightarrow\;
 \operatorname{UnnormalizedPresentationExistenceFor}(F).
\]

The conclusion uses the existing notion of a meromorphic presentation of \(M(\sigma,\pi,s)\).
It quantifies over Haar measures on \(F\), block shapes, irreducible admissible inducing
blocks and permutations. Its single entire denominator is nonvanishing in the stated
chamber, where the presentation agrees with the absolutely convergent standard intertwining
integral on \(K\)-finite inputs. See [UnnormalizedExistence.md](UnnormalizedExistence.md).

The implication is internal to the Library. It isolates the passage from character-induced
principal series to the prescribed function models of the inducing blocks. In the proposed
route, convergence estimates and meromorphic presentations for the principal series are
transferred through the distributional quotients. The source of the operator notation and
its meromorphic dependence is Mœglin–Waldspurger (1989), *Le spectre résiduel de GL(n)*,
§I.1, p. 607, `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
[Le spectre résiduel de GL(n), §I.1](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
