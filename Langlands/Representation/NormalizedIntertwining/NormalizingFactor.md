# The Rankin–Selberg normalizing factor of the intertwining operators of `GL_N`

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607:
  `r(σ, π, s) = ∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j)
  (L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))⁻¹`,
  with `inv(σ) = {(i, j) : i < j, σ(i) > σ(j)}`, `π̃_j` the contragredient of `π_j`, and,
  for `F` non-archimedean, the `L`- and `ε`-factors of Jacquet, Piatetski-Shapiro and
  Shalika. MW §I.2 (5), printed p. 609, records that for a Langlands quotient
  `L = L(δ_1[s_1], …, δ_r[s_r])` the factors are by definition the products over the
  essentially square-integrable data `δ_i[s_i]`.
- H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983): Theorem (2.7)(iii), printed p. 391, for the ε-factor
  `ε(s, π × π', ψ) = c q^{-ms}` of a pair of generic representations; §9, (9.4)–(9.5),
  printed pp. 458–463, for the L-factor of a pair of irreducible admissible
  representations through the Langlands classification.
- G. Henniart, *Une caractérisation de la correspondance de Langlands locale pour
  GL(n)*, Bull. Soc. Math. France 130 (2002), §2.8, printed p. 596, for the extension of
  `L`, `γ` and `ε` from pairs of essentially square-integrable representations to all
  pairs of irreducible representations, as products over their Langlands data.

## The pair factors

The factors used are the Library's factors through Langlands data, for the canonical
topological datum of `F`, a unitary additive character `ψ` and a Haar measure
`ν ∈ LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ`.

- `IsBlockPairLPolynomial F ψ ν π π' P` is the relation `L(s, π × π') = 1 / P(q^{-s})`
  given by `RankinSelberg.IsLanglandsPairLPolynomial` (JPSS (9.4), through tempered
  Langlands data). `IsBlockPairEpsilonFactor F ψ ν π π' e` is the relation
  `ε(s, π × π', ψ) = c q^{-ms}` for `e = (c, m)` given by
  `RankinSelberg.IsLanglandsPairEpsilonFactor` (the product over the pairs of
  essentially square-integrable data, MW §I.2 (5) and Henniart §2.8). Both relations are stated in the
  Library for groups `GL_{r+1}(F)` and `GL_{t+1}(F)`. The adapters here accept
  arbitrary ranks `n`, `t`, as for the Library's `IsPadicRankLPolynomial`, and are
  `False` when a rank is zero. The blocks of a block shape have positive size, so the
  zero case does not occur for them.
- `contragredientBlock π j` is the smooth contragredient `π̃_j` (the Library's
  `SmoothRep.contragredient`). The blocks are in the universe `max uF uV`, as the
  Library's pair factors require, and so is their contragredient.
- `IsInversionPairFactors F ψ ν σ π L e` says that, for every `(i, j) ∈ inv(σ)` (the
  Library's `permutationInversions`), `L i j` is the L-polynomial and `e i j` the
  ε-monomial of the pair `π_i × π̃_j`. These relations determine `L i j` and `e i j`
  (the Library's `IsLanglandsPairLPolynomial.unique` and
  `IsLanglandsPairEpsilonFactor.unique`). This module does not prove that they exist
  for irreducible admissible blocks. The Library formulates that existence through the
  Langlands classification: the proposition `LanglandsPairLFactorExistenceStatement`
  for the L-factors, and the propositions `LanglandsPairEpsilonBlockExistence` and
  `LanglandsPairEpsilonDataIndependence` together with the existence of square-integrable
  Langlands data for the ε-factors.

## The factor

Write `x = s_i - s_j`, `L(x, π_i × π̃_j) = 1 / P_{ij}(q^{-x})` and
`ε(x, π_i × π̃_j, ψ) = c_{ij} q^{-m_{ij} x}`, so that each factor of `r` is
`P_{ij}(q^{-1-x}) / (P_{ij}(q^{-x}) c_{ij} q^{-m_{ij} x})`. Then:

- `normalizingNumerator T σ L s = ∏_{(i,j) ∈ inv(σ)} P_{ij}(q^{-(1 + s_i - s_j)})`;
- `normalizingDenominator T σ L e s = ∏_{(i,j) ∈ inv(σ)} P_{ij}(q^{-(s_i - s_j)})
  c_{ij} q^{-m_{ij}(s_i - s_j)}`, using the Library's `RankinSelberg.epsilonMonomial`;
- `r(σ, π, ·)` is the rational function `normalizingNumerator / normalizingDenominator`
  of the `q^{-s_i}`.

`q` is the residue cardinality of `T` (the Library's `RankinSelberg.spectralPoint`
evaluates `q^{-x}`), and for `T = F.canonicalTopologicalData` it is the `q` of the pair
factors. Both numerator and denominator are entire in `s`, and neither vanishes
identically: each factor is a monomial times a value of a polynomial with constant term
`1` at `q^{-x}`. They can vanish together at a point where `r` is holomorphic after
cancellation. For example, for the trivial representations of `GL_2(F)` and `GL_1(F)`
the L-polynomial is `(1 - q^{1/2}Z)(1 - q^{-1/2}Z)`, and the factor of `r` reduces to
`(1 - q^{-3/2}Z) / (1 - q^{1/2}Z)` times the inverse ε-monomial. So the values of `r`
are not read off the two products at such points.

- `laurentEval T P t` evaluates a polynomial in variables `X_{inl i}`, `X_{inr i}` at
  `X_{inl i} = q^{-t_i}`, `X_{inr i} = q^{t_i}`; these values are exactly those of the
  Laurent polynomials in the `q^{-t_i}`.
- `IsNormalizingFactorPresentation T σ L e a b` says that `a / b` presents the rational
  function: `a` and `b` are Laurent polynomials in the `q^{-s_i}`, evaluated by
  `laurentEval`; `b(s) ≠ 0` for some `s`; and
  `a(s) · normalizingDenominator(s) = b(s) · normalizingNumerator(s)` for every `s`.
  The condition on `b` excludes `a = b = 0`, which satisfies the identity and presents
  nothing. A condition `b ≠ 0` on the polynomial would not do: in the doubled variables
  the polynomial `X_{inl i} X_{inr i} - 1` is nonzero and vanishes at every
  `(q^{-t}, q^{t})`.
- `IsNormalizingFactorValue F ψ ν σ π s z` says that `z` is the value `r(σ, π, s)`.
  There are pair factors `L`, `e` of the pairs in `inv(σ)` and a presentation `a / b`
  with `b(s) ≠ 0` such that `z = a(s) / b(s)`.
- `IsNormalizingFactorHolomorphicAt F ψ ν σ π s` says that some such value exists.

These describe the meromorphic function `r` correctly. If `b(s) ≠ 0`, then `a / b` is
holomorphic near `s`. It agrees with `normalizingNumerator / normalizingDenominator`
on the dense open set where the denominator does not vanish. So two presentations
regular at `s` give the same value. Conversely, if `r` is holomorphic at `s`, write
`r = a / b` in lowest terms in the Laurent polynomial ring, which is a unique
factorization domain. Then `b(s) ≠ 0`. This module does not prove these facts. The
normalized operator (module `Langlands.Representation.NormalizedIntertwining.Normalized`)
uses the numerator and denominator directly, with all denominators cleared.
