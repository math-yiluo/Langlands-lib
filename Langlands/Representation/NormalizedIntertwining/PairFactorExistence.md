# Existence of the Rankin–Selberg factors of the normalizing factor

## Statement

`InversionPairFactorsExistence` says the following. Let `π_1, …, π_m` be irreducible
admissible representations of the blocks `GL_{N_i}(F)` and `σ ∈ S_m`. Then there are
polynomials `L i j ∈ ℂ[X]` and pairs `e i j = (c, m) ∈ ℂ^× × ℤ` with
`IsInversionPairFactors F ψ ν σ π L e`: for every `(i, j) ∈ inv(σ)`,
`L(s, π_i × π̃_j) = 1 / (L i j)(q^{-s})` and `ε(s, π_i × π̃_j, ψ) = c q^{-ms}` in the
sense of the Library's `RankinSelberg.IsLanglandsPairLPolynomial` and
`RankinSelberg.IsLanglandsPairEpsilonFactor`, the factors through Langlands data.

`F : PadicField p` carries its canonical topological datum, `ψ` is a unitary additive
character of `F`, and `ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`
is a Haar measure on `F` self-dual for `ψ`. The blocks are smooth representations in the
universe `max uF uV`, as the Library's Rankin–Selberg factors require. The operators
`M(σ, π, s)` and `N(σ, π, s)`, their presentations, holomorphy and values are those of the
modules `Langlands.Representation.NormalizedIntertwining.Basic` and
`Langlands.Representation.NormalizedIntertwining.Normalized`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607 (the factor `r(σ, π, s)`; for nonarchimedean `F` its `L`-
  and `ε`-factors are "ceux définis dans [JPSS] (voir aussi [Sh 1])") and §I.2 (5), printed
  p. 609 (the factors of Langlands quotients are the products over the essentially
  square-integrable data). The bibliography of the main article, printed p. 666, identifies
  [JPSS] as the 1983 *Rankin–Selberg convolutions* and [Sh 1] as Shahidi's 1983 Compositio
  article; the bibliography on printed p. 674 belongs to the appendix and has its own labels.
- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–463 (MW's [JPSS]), Theorem (2.7)(iii), printed p. 391 (the
  ε-factor of a generic pair is a monomial `c q^{-ms}`), and §9, (9.4)–(9.5), printed
  pp. 458–463 (the L-factor of a pair through the Langlands classification).
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295 (MW's [Sh 1]), introduction, printed pp. 271–272, and
  Theorem 3.1, printed pp. 288–289: Langlands' normalizing factor for `GL(n)`, built from
  the pair `L`-functions of [JPSS] and from root numbers obtained from local coefficients
  (monomials in `q^{-s}` by Proposition 3.1 there).
- G. Henniart, *Une caractérisation de la correspondance de Langlands locale pour GL(n)*,
  Bull. Soc. Math. France 130 (2002), §2.8, printed p. 596 (the extension of `L` and `ε`
  to all pairs of irreducible representations by products over Langlands data).

## Remarks

- For each pair the relations determine the factors (the Library's
  `IsLanglandsPairLPolynomial.unique` and `IsLanglandsPairEpsilonFactor.unique`), so the
  statement is the existence half.
- The Library also states the existence of pair L-factors through the Langlands
  classification as `LanglandsPairLFactorExistenceStatement`; this statement is the form
  in which the factors enter `IsNormalizedPresentation`.
- This module states the existence and does not prove it.
