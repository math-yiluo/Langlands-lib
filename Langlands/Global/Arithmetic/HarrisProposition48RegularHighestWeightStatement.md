# Regular highest weight from the induced complex-place parameters

Module `Langlands.Global.Arithmetic.HarrisProposition48RegularHighestWeightStatement`.
One Prop-valued definition; nothing is proved here.

## Statement

### `Proposition48InducedParameterRegularHighestWeightStatement.{uF}`

- Hypotheses: a problem `Q : Proposition48Problem` (fields `E ⊆ E'`, both CM,
  and a Hecke character `ξ` of `E'`) with
  - `IsAlgebraicAfterTwist (Module.finrank Q.E Q.E' - 1) Q.ξ`: `ξ` is
    algebraic after the norm twist of parity `[E' : E] - 1`
    (`Langlands/Global/Arithmetic/HarrisSetup.lean`);
  - `IsRelativelySpaced Q.E Q.ξ`: weights at distance at least `2` above every
    place of `E` (`Langlands/Global/Arithmetic/HarrisProposition48SpacedData.lean`);
  - `IsConjugateInverse Q.ξ`: `ξ ∘ c = ξ⁻¹`;

  and, for `r : ℕ`, a cuspidal class `c` over `E` of `GL_(r+1)` with
  `Q.HasInducedComplexPlaceParameters c`: at every complex place `v` of `E`, `c`
  has an actual parameter that is, up to order, the list of parameters of `ξ` at
  the places of `E'` above `v`
  (`Langlands/Global/Arithmetic/HarrisProposition48ExactStabilizerParameterData.lean`).
- Conclusion: `c.HasRegularHighestWeight`
  (`Langlands/Automorphic/RegularHighestWeight.lean`): the infinitesimal
  character of `c` is that of an irreducible algebraic representation of
  `∏_σ GL_(r+1)(ℂ)` whose highest weight is integral and strictly decreasing at
  every embedding index.

The statement has the hypotheses and the shape of
`Proposition48InducedParameterRegularAlgebraicStatement`
(`HarrisProposition48MackeyTransportStatement`), with two changes: relative
regularity (`IsRelativelyRegular`) is strengthened to weights at distance at
least `2` (`IsRelativelySpaced`), and the conclusion regular algebraic
(`IsRegularAlgebraic`) is strengthened to regular highest weight. That
statement also assumes the totally complex archimedean bridge
`CuspidalComplexParameterBridgeTCStatement.{0}`; this one does not, because the
Library proves the bridge as `cuspidalComplexParameterBridgeTC`
(`Langlands/Automorphic/CuspidalComplexParameterBridgeProof.lean`).

## Why it holds

Let `n = [E' : E]`. `E` is CM, so all its archimedean places are complex, and
above a complex place `v` there are `n` places of `E'`. So the induced list at
`v` has `n` entries, one per place `w` of `E'` above `v`, and the length clause
of `HasComplexPlaceParameter` forces `r + 1 = n`.

A complex character datum `d` is `z ↦ (z/|z|)^weight · |z|^(2 · exponent)`, so
its `z`- and `z̄`-exponents are `weight/2 + exponent` and
`exponent - weight/2`. For the entry of `w`:

- conjugate inversion makes `exponent = 0`, so the `z`-exponent is `weight/2`
  and the `z̄`-exponent is its negative;
- algebraicity after the twist of parity `n - 1` makes every weight congruent
  to `n - 1` modulo `2`, so the exponents lie in `(n - 1)/2 + ℤ` and the
  difference of two weights is even;
- for two places `w ≠ w'` above `v`, the quotient of the components of `ξ` on
  `E_vˣ ≅ ℂˣ` is `z ↦ (z/z̄)^((weight - weight')/2)` (read through
  `complexPlaceParameterTransport`, which at most changes the sign of both
  weights). `IsRelativelySpaced` says that this quotient is not
  `(z/z̄)^k` for `k ∈ {-1, 0, 1}`, so `|weight - weight'| ≥ 4` and the
  `z`-exponents of distinct entries are at distance at least `2`; so are the
  `z̄`-exponents.

At each of the two embedding indices of `v`, the infinitesimal character
matching the list (`ComplexPlaceParameter.MatchesInfinitesimalCharacter`, which
the bridge shows `c` has) is that of highest weight `μ` with
`μ_i = a_i - (n + 1)/2 + i`, where `a_1 > ⋯ > a_n` are the exponents in
decreasing order. The exponents lie in `(n - 1)/2 + ℤ`, so `μ` is integral, and
`μ_i - μ_(i+1) = a_i - a_(i+1) - 1 ≥ 1`, so `μ` is strictly decreasing. This is
`IsRegularHighestWeightCharacter`.

## Sources and provenance

The statement is a derived interface. Its mathematical content is the
computation above; the sources say where the hypothesis is used.

- Henniart (2001), *Sur la conjecture de Langlands locale pour GL_n*, J.
  Théor. Nombres Bordeaux 13, §5.5, Théorème 5.5 (printed p. 179): the theorem
  of Clozel and Kottwitz with multiplicity, under hypothesis (ii), algebraic
  and regular at infinity. The Library's form of this theorem,
  `Harris1998Theorem12CuspidalMultiplicityStatement`
  (`Langlands/Galois/Harris1998MultiplicityStatement.lean`), assumes regular
  highest weight (`HasRegularHighestWeight`). §5.10 (printed p. 181)
  applies Théorème 5.5 in the descent step of the recursion.
- Kottwitz (1992), *On the λ-adic representations associated to some simple
  Shimura varieties*, Invent. Math. 108, remark after Theorem 1 (printed
  p. 658): regular highest weight is the hypothesis under which the
  cohomology lies in the middle degree.
- Harris (1998), *The local Langlands conjecture for GL(n) over a p-adic
  field, n < p*, Invent. Math. 134, Proposition 4.8 and its proof (printed
  pp. 202–203): the class constructed is a weak automorphic induction of `ξ`;
  the statement concerns classes with the archimedean parameters of such an
  induction.
