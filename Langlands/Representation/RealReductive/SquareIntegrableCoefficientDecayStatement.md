# SquareIntegrableCoefficientDecayStatement

`Langlands.RealReductive.SquareIntegrableCoefficientDecayStatement` is
Harish-Chandra's theorem that a square-integrable function which is
\(K\)-finite on both sides and finite under the centre of the enveloping
algebra lies in the Schwartz space, stated for matrix coefficients on
\(^{0}G=\ker H_G\) (`R.zeroGroup`) of a linear real reductive group of
inner type, with the seminorms of order zero. The module states the
proposition and does not prove it.

## Statement

Let `R` be a linear real reductive group of inner type, with maximal compact
subgroup \(K\) (`R.maximalCompact`), Iwasawa coordinates \(d\) and a Haar
measure \(\mu\) on \(^{0}G\). The measurable structure on \(^{0}G\) is its
Borel structure. Let \(\pi\) be a Hilbert representation of
\(G\) and assume:

1. each \(\pi(k)\), \(k\in K\), preserves the inner product;
2. `dπ` is a complex Lie algebra action of
   \(\mathfrak g_{\mathbb C}\) (`R.complexLieAlgebra`) on the smooth
   \(K\)-finite vectors (`harishChandraSpace R π.toFrechet`) with
   \(d\pi(1\otimes X)v\) equal to the derivative `lieDerivativeFrechet` of
   \(\pi\) at \(v\) in the direction \(X\), for every \(X\in\mathfrak g\);
3. \(x\) is a \(K\)-finite vector and \(y\) a smooth \(K\)-finite vector;
4. the vectors \(d\pi(z)y\), \(z\in Z(\mathfrak g_{\mathbb C})\)
   (`R.envelopingCenter`, acting through the universal property of the
   enveloping algebra), span a finite-dimensional space
   (`IsEnvelopingCenterFinite R dπ ⟨y, hy⟩`);
5. the coefficient \(g\mapsto\langle x,\pi(g)y\rangle\) on \(^{0}G\) is in
   \(L^2(\mu)\) (`MemLp … 2 μ`).

Then for every real \(r\ge 0\)

\[
  \nu_r(f)=\sup_{g\in{}^{0}G}\ |\langle x,\pi(g)y\rangle|\,
  \Xi(g)^{-1}(1+\sigma(g))^{r}<\infty ,
\]

where \(\Xi\) is the restriction of `RealReductiveGroup.sphericalXi d` to
\(^{0}G\), \(\sigma\) the restriction of the Cartan length `R.cartanLength`,
and \(\nu_r\) is `Langlands.HarishChandraSchwartz.nu` with these weights.
These are the seminorms of order zero of Harish-Chandra's Schwartz space
(Harish-Chandra 1966, §9, p. 19).

The conclusion is that of `DiscreteSeriesCoefficientDecayStatement`
(S6.7 of the design note `notes/representation/real-reductive-groups-design.md`),
with the same weights and the same `nu`, so that S6.7 concerns the special
case of an irreducible discrete series with a continuous scalar action of
\(A_G\). Together with the discrete-series existence criterion, this
estimate gives S6.7.

## Source

Harish-Chandra, *Discrete series for semisimple Lie groups II* (Acta Math.
116, 1966), §33, p. 77. There \(G\) is a connected semisimple Lie group
with a maximal compact subgroup \(K\) (§1, p. 2), a measurable function is
called \(K\)-finite when its left and right translates under \(K\) span a
finite-dimensional space, and \(\mathfrak z\) is the centre of the
universal enveloping algebra of \(\mathfrak g_{\mathbb C}\), acting by
differential operators.

- **Lemma 65.** A \(K\)-finite, \(\mathfrak z\)-finite function \(f\) in
  \(C^\infty(G)\cap L^2(G)\) satisfies
  \(|f(x)|\le c\,\Xi(x)(1+\sigma(x))^{r}\) for some \(c,r\ge 0\). Its proof
  is §38, p. 89.
- **Corollary 1.** A \(K\)-finite, \(\mathfrak z\)-finite function \(f\) in
  \(L^2(G)\) lies in the Schwartz space \(\mathcal C(G)\). Its proof
  (pp. 77–78) shows that \(f\) is analytic, forms from the
  \(K\times K\)-translates of \(f\) a \(\mu\)-spherical function of
  index zero, and concludes with Lemmas 42 and 43, whose proofs fill
  Part II (§§26–31, pp. 54–75), with Lemma 65 supplying their hypothesis.

Membership in \(\mathcal C(G)\) contains the finiteness of every
seminorm of order zero, which is the conclusion here.

## From the function form to coefficients on \(^{0}G\)

Put \(f(g)=\langle x,\pi(g)y\rangle\) for \(g\in{}^{0}G\).

- *Right \(K\)-finiteness*: \(f(gk)=\langle x,\pi(g)\pi(k)y\rangle\), and the
  vectors \(\pi(k)y\) span a finite-dimensional space because \(y\) is
  \(K\)-finite.
- *Left \(K\)-finiteness*: by hypothesis 1, \(\pi(k)^{*}=\pi(k^{-1})\), so
  \(f(k^{-1}g)=\langle\pi(k)x,\pi(g)y\rangle\), and the vectors \(\pi(k)x\)
  span a finite-dimensional space because \(x\) is \(K\)-finite.
- *\(Z(\mathfrak g_{\mathbb C})\)-finiteness*: since \(y\) is smooth and
  \(d\pi\) agrees with the derivative of \(\pi\) on \(1\otimes\mathfrak g\),
  the differential operator of \(z\in U(\mathfrak g_{\mathbb C})\) applied
  to \(f\) is \(g\mapsto\langle x,\pi(g)\,d\pi(z)y\rangle\). For central
  \(z\) these functions lie in the span of the coefficients
  \(\langle x,\pi(\cdot)w\rangle\), \(w\) in the finite-dimensional span of
  hypothesis 4.
- *Square integrability* is hypothesis 5.

The passage from a connected semisimple group to \(^{0}G\) follows S6.7 of
the design note; in more detail it runs as follows.

*Components.* By the Cartan decomposition \(^{0}G=K\exp(\mathfrak p\cap{}^{0}\mathfrak g)\)
every component of \(^{0}G\) meets \(K\), so the identity component \(H\)
is an open subgroup of finite index and \(^{0}G=\bigsqcup_i k_iH\) with
finitely many \(k_i\in K\). The restriction of \(\mu\) to \(H\) is a Haar
measure of \(H\), so \(f\in L^2(^{0}G)\) gives \(f_i\in L^2(H)\) for
\(f_i(h)=f(k_ih)=\langle\pi(k_i^{-1})x,\pi(h)y\rangle\) (hypothesis 1), a
coefficient of the same kind with the \(K\)-finite vector
\(x_i=\pi(k_i^{-1})x\).

*Centre and derived group.* Let \(C\) be the identity component of the
centre of \(H\), which is compact (S1.4 (ii)), and \(S\) the derived group
of \(H\), the analytic subgroup with Lie algebra \(\mathfrak s=[\mathfrak g,\mathfrak g]\),
a closed connected linear semisimple group. Since \(K\cap H\) is a maximal
compact subgroup of \(H\) and \(C\) is compact and central, \(C\subseteq K\cap H\).
The Cartan involution preserves \(\mathfrak s\), \(S=(K\cap S)\exp(\mathfrak p\cap\mathfrak s)\),
and \(K\cap S\) is a maximal compact subgroup of \(S\); moreover
\(K\cap H=C\,(K\cap S)\). Multiplication \(C\times S\to H\) is a surjective
homomorphism whose kernel \(\{(z,z^{-1}):z\in C\cap S\}\) is finite
(\(C\cap S\) is compact, and discrete because the Lie algebra of \(C\) meets
\(\mathfrak s\) in \(0\)). It therefore pushes the product of Haar measures
forward to a positive multiple of Haar measure on \(H\):
\(\int_H|f_i|^2=c_0\int_S\int_C|f_i(cs)|^2\,dc\,ds\), with \(dc\) normalized.

*Splitting by characters of \(C\).* As \(C\subseteq K\) acts unitarily on the
finite-dimensional span of \(\pi(K)y\), \(y=\sum_\chi y_\chi\) is a finite sum
of vectors with \(\pi(c)y_\chi=\chi(c)y_\chi\) for distinct characters
\(\chi\) of \(C\), each \(y_\chi\) a linear combination of vectors
\(\pi(c_j)y\). Since \(C\) commutes with \(S\),
\(f_i(cs)=\sum_\chi\chi(c)\,f_{i,\chi}(s)\) with
\(f_{i,\chi}(s)=\langle x_i,\pi(s)y_\chi\rangle\), and orthogonality of
characters gives \(\int_C|f_i(cs)|^2\,dc=\sum_\chi|f_{i,\chi}(s)|^2\). Hence
every \(f_{i,\chi}\) lies in \(L^2(S)\).

*Hypotheses of Corollary 1 on \(S\).* \(x_i\) is \(K\)-finite, and \(y_\chi\)
is \((K\cap H)\)-finite because the projection onto the \(\chi\)-component
commutes with \(\pi(K\cap H)\); so \(f_{i,\chi}\) is \((K\cap S)\)-finite on
both sides (left translation as above, by hypothesis 1). The Lie algebra
decomposes as the direct sum of the ideals \(\mathfrak z(\mathfrak g)\) and
\(\mathfrak s\), so the centre of \(U(\mathfrak s_{\mathbb C})\) lies in
\(Z(\mathfrak g_{\mathbb C})\). As \(\operatorname{Ad}(c)\) is trivial on
\(\mathfrak g\) for \(c\in C\), each \(\pi(c_j)\) commutes with the
derivatives of \(\pi\), so the vectors \(d\pi(z)y_\chi=\sum_j a_j\pi(c_j)\,d\pi(z)y\)
for central \(z\in U(\mathfrak s_{\mathbb C})\) lie in the
finite-dimensional space \(\sum_j\pi(c_j)W\), where \(W\) is the span of
hypothesis 4; as for \(f\) above, this makes \(f_{i,\chi}\) finite under the
centre of \(U(\mathfrak s_{\mathbb C})\). Corollary 1 for \(S\) and
\(K\cap S\) then gives, for every \(r\ge 0\), a bound
\(|f_{i,\chi}(s)|\le c\,\Xi_S(s)(1+\sigma_S(s))^{-r}\) on \(S\).

*Weights.* The Iwasawa coordinates induce Iwasawa coordinates on \(S\): the
split part meets \(\mathfrak s\) in a maximal abelian subspace of
\(\mathfrak p\cap\mathfrak s\), the nilpotent part lies in \(\mathfrak s\), and
on \(S\) the \(A\)-coordinate and \(\rho\) restrict to those of \(S\).
\(\Xi(s)\) is the integral over \(K\) of a positive function; keeping only
the open subgroup \(K\cap H=C\,(K\cap S)\), on which the integrand does not
depend on the \(C\)-factor, gives \(\Xi(s)\ge[K:K\cap H]^{-1}\,\Xi_S(s)\) for
\(s\in S\). On \(S\) the Cartan decomposition is that of \(G\), so
\(\sigma\) and the Cartan length \(\sigma_S\) of \(S\) are lengths of the same
\(\mathfrak p\cap\mathfrak s\)-coordinate for two norms, hence
\(1+\sigma\le c'(1+\sigma_S)\). Finally \(\Xi\) and \(\sigma\) are left
\(K\)-invariant and \(k_ic\in K\), so for \(g=k_ics\)
\[
  |f(g)|\,\Xi(g)^{-1}(1+\sigma(g))^{r}
  \le\sum_\chi|f_{i,\chi}(s)|\,\Xi(s)^{-1}(1+\sigma(s))^{r},
\]
which is bounded on \(S\) by the two comparisons and the bounds for the
\(f_{i,\chi}\). This is the conclusion on all of \(^{0}G\).

## Which hypotheses serve what

- *Used by the mathematics*: the \(K\)-finiteness of \(x\) and \(y\) and
  hypothesis 1 give the two-sided \(K\)-finiteness of \(f\); hypothesis 4
  gives its \(\mathfrak z\)-finiteness; hypothesis 5 its square
  integrability. These are the three hypotheses of Corollary 1. Lemma 65
  assumes smoothness in addition; the proof of Corollary 1 first shows that
  such an \(f\) is analytic and then applies the lemma.
- *Used by the formulation*: the smoothness of \(y\) and the action `dπ`
  with hypothesis 2 express \(Z(\mathfrak g_{\mathbb C})\)-finiteness of
  the coefficient through the vector \(y\); a Harish-Chandra module
  structure (`IsHarishChandraModuleOf`) is not required, only the agreement
  of `dπ` with the derivative of \(\pi\). The Iwasawa coordinates \(d\) define
  \(\Xi\); the Haar measure \(\mu\) defines \(L^2\). The hypothesis
  `R.IsInnerType` is the scope under which the design note states S6.7
  and its results on \(^{0}G\); it keeps that special case direct.

No irreducibility, discrete-series, admissibility or unitarity on all of
\(^{0}G\) is assumed: Corollary 1 needs none of them, and hypothesis 1
replaces unitarity, which is only used on \(K\).

## Related statements

`Langlands.Shimura.KottwitzReal.HarrisNormOneCoefficientDecayStatement`
states an estimate of this kind for the \(K_\infty\)-finite coefficients of
a discrete series of the norm-one group of a Harris datum, with the weight
written through the distinguished height. Mathematically it is an
instance of this statement; this module does not connect them formally.

[Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966)](https://projecteuclid.org/journals/acta-mathematica/volume-116/issue-none/Discrete-series-for-semisimple-Lie-groups-II--Explicit-determination/10.1007/BF02392813.pdf).
