# Decay of Eisenstein series minus their constant term along a standard parabolic: proof

Module `Langlands.Global.AdelicEisensteinConstantTermDecayProof`, namespace `Langlands.Global`.

`Langlands.Global.eisensteinConstantTermDecay` proves
`Langlands.Global.EisensteinConstantTermDecayStatement` with no hypothesis beyond those of the
statement. For the data of `EisensteinWeakConstantTermApproximationStatement` up to a proper
subset `J` of the simple roots (`φ ∈ A^2_P`, a pointwise meromorphic continuation `(E, D)` of
`E(φ, λ)` with `D ⊇ i𝔞_P^*`, real linear coordinates `e`, a compact set `C` of coordinates and
an algebraic Siegel setup with `K` Iwasawa for its standard minimal parabolic), there is `m`
such that for every threshold `t`, compact `Ω ⊆ G(𝔸)` and `k` one constant `B` gives

```text
‖E(i e(x))(z b ω) − E(i e(x))_Q(z b ω)‖ ≤ B δ(b)^{1/2} (1 + R)^m e^{−k s}
```

for `x ∈ C`, `z ∈ A_G`, `b` in the weak simple-root chamber `|β(b)| ≥ t`, `ω ∈ Ω`, and all `R`,
`s` with `|log |β(b)|| ≤ R` for every simple root `β` and `s ≤ log |α(b)|` for every `α ∉ J`.
Here `E_Q` is the constant term along the unipotent radical of the standard parabolic `Q = Q_J`.
[Statement](AdelicEisensteinConstantTermDecayStatement.md)

The result is Lemma 3.1 of P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426
(2023) 109107, published pp. 10–11 (the variant of Mœglin–Waldspurger, *Spectral decomposition
and Eisenstein series* (1995), Lemma I.2.10, printed pp. 30–34, for a standard parabolic `Q`
with `β_Q = inf_{α ∉ J} α`), applied to the Eisenstein series uniformly for `λ ∈ i e(C)` with
the input bounds of Delorme's Proposition 4.1 (§4.2, p. 17).

## Proof

The theorem is

```text
eisensteinConstantTermDecayReduction
  (eisensteinUnitaryUniformGrowthReduction eisensteinMeromorphicContinuation.{0})
  eisensteinUnitaryExponent
```

The proof uses the public continuation theorem at universe zero and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

### The reduction

`eisensteinConstantTermDecayReduction` proves
`EisensteinUnitaryUniformGrowthStatement → EisensteinUnitaryExponentStatement →
EisensteinConstantTermDecayStatement`. It takes the exponent `m` of the shift equations and
bounds the derivatives of `E(i e(x))` on the chambers by the Library's chamber bound
`StandardParabolicFamily.constantTerm_chamber_bound`, with an exponent independent of the order
of differentiation. It telescopes `E − E_Q` along a chain of standard indices from `Δ` down to
`J`, bounds each step by the Library's form of Mœglin–Waldspurger I.2.10
(`StandardParabolicFamily.exists_constantTermStep_decay`), and removes the central variable `z`
by the unitary central character of `E(λ)` at imaginary `λ`.
[Reduction](AdelicEisensteinConstantTermDecayReduction.md)

### Uniform moderate growth

The first premise, `EisensteinUnitaryUniformGrowthStatement`, is
`eisensteinUnitaryUniformGrowthReduction eisensteinMeromorphicContinuation.{0}`.

`eisensteinUnitaryUniformGrowthReduction` proves
`EisensteinMeromorphicContinuationStatement.{0} → EisensteinUnitaryUniformGrowthStatement`. It
identifies the supplied pointwise continuation `E` with the Fréchet-valued continuation near
the unitary axis by uniqueness from the regular region, lifts it to a weakly holomorphic map into
one space of functions of uniform moderate growth on a neighbourhood of each unitary parameter,
covers the compact set `i e(C)` by finitely many such neighbourhoods with a common level and
exponent, and compares the Fréchet seminorms with the bounds of `IsUniformGrowthFamily`. The
case of an embedding of size zero is proved separately.
[Growth reduction](AdelicEisensteinUnitaryGrowthReduction.md)

`eisensteinMeromorphicContinuation.{0} : EisensteinMeromorphicContinuationStatement.{0}` is the
meromorphic continuation of Eisenstein series over number fields in `Type`, with values in the
Fréchet spaces of functions of uniform moderate growth (Bernstein–Lapid, *On the meromorphic
continuation of Eisenstein series* (2024), Theorem 2.3 (1), journal p. 191, in the form of the
Corollary at the end of §8.6, journal p. 226). It is

```text
eisensteinMeromorphicContinuation_of_analyticSystem meromorphicContinuationHolomorphic
  (eisensteinAnalyticSystem_of_localFiniteness_of_domination uniformGrowthLocalFiniteness
    eisensteinSystemDomination)
```

1. `uniformGrowthLocalFiniteness` is the local finiteness theorem in the spaces of functions of
   uniform moderate growth (Bernstein–Lapid, Theorem 7.2).
   [Local finiteness](AdelicLocalFinitenessProof.md)
2. `eisensteinSystemDomination` is the Proposition of Bernstein–Lapid §8.4 in domination form.
   [Domination](AdelicEisensteinSystemDominationProof.md)
3. `eisensteinAnalyticSystem_of_localFiniteness_of_domination` combines the two into
   `EisensteinAnalyticSystemStatement`.
   [Analytic system](AdelicEisensteinAnalyticSystemReduction.md)
4. `eisensteinMeromorphicContinuation_of_analyticSystem` applies the holomorphic part of the
   principle of meromorphic continuation, `meromorphicContinuationHolomorphic` (Bernstein–Lapid,
   Theorem 3.3), to the analytic system. Lean instantiates the universe levels at zero, as the
   growth reduction requires.
   [Continuation](AdelicEisensteinContinuationReduction.md),
   [principle](../Analysis/Meromorphic/ContinuationPrincipleHolomorphicProof.md)

The module `Langlands.Global.AdelicEisensteinUnitaryExponentProof` composes the same four
theorems in the same way for its own use.

### Subunitary exponents

The second premise, `EisensteinUnitaryExponentStatement`, is `eisensteinUnitaryExponent`: for
`x ∈ C` the constant terms of `E(i e(x))` along every standard parabolic satisfy shift equations
of one order `m` with roots bounded by `δ^{1/2}` (Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series* (2011), Proposition 4, (13) and Lemma 6; Delorme 2023,
(4.2)–(4.4)).
[Exponent proof](AdelicEisensteinUnitaryExponentProof.md)

## Correspondence with Delorme's route

Delorme deduces the bound for `E − E_Q` from Lemma 3.1 with the derivative bounds of
Proposition 4.1. Here these derivative bounds are not taken from a proof of Proposition 4.1:
the reduction derives them from the uniform moderate growth of the continued series and the
subunitary shift equations of its constant terms, which are also the two Eisenstein inputs from
which `eisensteinUniformTemperedness_of_criterion` derives Proposition 4.1.
