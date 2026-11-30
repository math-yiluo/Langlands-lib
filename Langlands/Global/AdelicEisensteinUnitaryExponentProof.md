# Subunitary exponents of constant terms of Eisenstein series at unitary parameters: proof

Module `Langlands.Global.AdelicEisensteinUnitaryExponentProof`, namespace `Langlands.Global`.

`Langlands.Global.eisensteinUnitaryExponent` proves
`Langlands.Global.EisensteinUnitaryExponentStatement` with no hypothesis beyond those of the
statement. For `φ ∈ A^2_P`, a pointwise meromorphic continuation `(E, D)` of `E(φ, λ)` with
`D ⊇ i𝔞_P^*`, real linear coordinates `e` and a compact set `C` of coordinates, there is one
`m` such that for every standard parabolic family `𝓕`, every standard index `J` and every
`x ∈ C` the constant term of `E(i e(x))` along `P_J` satisfies
`𝓕.HasSubunitaryShiftEquations J m`.
[Statement](AdelicEisensteinUnitaryExponentStatement.md)

The result is that of Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), Proposition 4, (13) and Lemma 6, printed pp. 321–322, in the uniform
form of Delorme, *On the spectral theorem of Langlands* (2023), (4.2)–(4.4), published PDF
§4.1, pp. 16–17.

## Proof

The theorem is

```text
eisensteinUnitaryExponentFrechetReduction
  eisensteinMeromorphicContinuation_zero
  eisensteinConstantTermExponentLabels_of_signs
```

`eisensteinUnitaryExponentFrechetReduction` proves
`EisensteinMeromorphicContinuationStatement.{0} → EisensteinConstantTermExponentLabelsStatement →
EisensteinUnitaryExponentStatement`. From the regular labels it takes bounds `b` and `n` and
sets `m = b (n + 1)`. At regular parameters the labels give a difference equation of degree
`m` with roots entire in `λ`. The Fréchet-valued continuation makes each compact radical
average of `E(λ)` meromorphic in coordinates with domain of holomorphy `D`, so the equation
extends from the regular region to `D`, which contains the unitary parameters. The bound on the
roots at unitary parameters is part of the regular labels.
[Reduction](AdelicEisensteinUnitaryExponentReduction.md)

The module supplies the two premises in four private theorems. Each is a composition of
theorems of the Library.

### Meromorphic continuation

`eisensteinMeromorphicContinuation_zero : EisensteinMeromorphicContinuationStatement.{0}` is
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series* (2024), Theorem
2.3 (1), journal p. 191, in the Fréchet form of the Corollary at the end of §8.6, journal
p. 226, for number fields in `Type`.

1. `uniformGrowthLocalFiniteness` is the local finiteness theorem for the system `Ξ_main` in
   the spaces of functions of uniform moderate growth (Bernstein–Lapid, Theorem 7.2).
   [Local finiteness](AdelicLocalFinitenessProof.md)
2. `eisensteinSystemDomination` is the Proposition of §8.4 in domination form: the system
   characterizing the Eisenstein series implies `Ξ_main`, its solutions are automorphic, and at
   regular parameters the Eisenstein series is its only solution.
   [Domination](AdelicEisensteinSystemDominationProof.md)
3. `eisensteinAnalyticSystem_of_localFiniteness_of_domination` combines the two into
   `EisensteinAnalyticSystemStatement`.
   [Analytic system](AdelicEisensteinAnalyticSystemReduction.md)
4. `eisensteinMeromorphicContinuation_of_analyticSystem` applies the holomorphic part of the
   principle of meromorphic continuation, `meromorphicContinuationHolomorphic`
   (Bernstein–Lapid, Theorem 3.3), to the analytic system. Lean instantiates the universe
   levels of the principle at zero.
   [Continuation](AdelicEisensteinContinuationReduction.md),
   [principle](../Analysis/Meromorphic/ContinuationPrincipleHolomorphicProof.md)

### Signs of the exponents of square-integrable inducing forms

`squareIntegrableInducedExponentSigns : SquareIntegrableInducedExponentSignsStatement` is the
sign input of Lapid's Lemma 6: for `φ ∈ A^2_{P_I}` and `Q ≤ I`, the real part of a normalized
exponent of the constant term of `φ` along `P_Q` is a nonpositive combination of the simple
roots of `I` restricted to `A_Q`.
[Statement](AdelicSquareIntegrableInducedExponentSignsStatement.md)

1. `squareIntegrableInducedFormSiegelGrowth` bounds every iterated orbit derivative of a
   square-integrable inducing form on Siegel chambers by the square root of the Siegel modulus,
   from finite square mass on the norm-one Levi quotient.
   [Siegel growth](AdelicSquareIntegrableInducedSiegelGrowth.md)
2. `squareIntegrableInducedChamberGrowth` (private) is its case for the empty list of
   derivatives, which is the form itself. This is
   `SquareIntegrableInducedChamberGrowthStatement`.
3. `squareIntegrableInducedRayGrowthReduction` passes the chamber bound to the constant term
   along `P_Q` by averaging over the compact rational quotient of the unipotent radical, and
   restricts it to the powers of a fundamental split point. Its conclusion is, term for term,
   `SquareIntegrableInducedRelativeRayGrowthStatement`; Lean accepts it for that proposition by
   unfolding the two definitions.
   [Ray growth](AdelicSquareIntegrableInducedRayGrowthReduction.md)
4. `squareIntegrableInducedExponentSignsReduction` derives the signs from the ray bound: a
   generalized exponent in the span of the split translates inherits the growth, which bounds
   the normalized eigenvalue on every relative fundamental axis.
   [Sign reduction](AdelicSquareIntegrableInducedExponentSignsReduction.md)

Lapid's proof of Lemma 6 cites Mœglin–Waldspurger, *Spectral decomposition and Eisenstein
series* (1995), I.4.11, pp. 74–77. The route above instead derives the signs from pointwise
growth along rays, the step used in Delorme 2023, Proposition 3.6. Its conclusion has
nonpositive coefficients, which suffices for the norm bound at unitary parameters.

### Regular exponent labels

`eisensteinConstantTermExponentLabels_of_signs : EisensteinConstantTermExponentLabelsStatement`
gives, at sufficiently regular `λ`, the constant term of `E(φ, λ)` along every standard
parabolic of every standard family as a sum of at most `b` functions with polynomial orbits of
degree at most `n`, with exponents affine in `λ` and subunitary at unitary parameters (Lapid's
Proposition 4, (12), (13) and Lemma 6; Delorme's (4.4) for the uniform degrees).
[Statement](AdelicEisensteinConstantTermExponentLabelsStatement.md)

It is `eisensteinRegularLabelsReduction` applied to the automorphic exponent decomposition and
to `squareIntegrableInducedExponentSigns`. The reduction transports the inducing data to a
standard parabolic and a compact subgroup in good position, expands the constant terms of the
resulting series by the constant-term formula, and carries the labels to every other standard
family by rational conjugacy.
[Label reduction](AdelicEisensteinRegularLabelsReduction.md),
[one family](AdelicEisensteinRegularLabelsOneFamily.md)

The exponent decomposition (`AutomorphicExponentDecompositionStatement.{0}`) is obtained as
follows.

1. `parabolicLeviCenterRestriction` gives a finite algebra map from the centre of the
   enveloping algebra of `G(F_∞)` to that of a Levi `M(F_∞)`, compatible with the restriction
   to the Levi of functions invariant under the unipotent radical (Mœglin–Waldspurger I.2.17).
   [Centre restriction](../Automorphic/GroupSchemeLeviCenterRestrictionProof.md)
2. `arithmeticHarishChandraFiniteness_of_leviCenterRestriction` derives arithmetic
   Harish-Chandra finiteness from it.
   [Arithmetic finiteness](../Automorphic/GroupSchemeArithmeticHarishChandraInduction.md)
3. `parabolicHarishChandraFiniteness_of_arithmetic_and_center` combines the two into
   Harish-Chandra finiteness on parabolic quotients.
   [Parabolic finiteness](../Automorphic/GroupSchemeHarishChandraParabolicReduction.md)
4. `automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness` gives the
   decomposition of automorphic functions on `U_J(𝔸) M_J(F) \ G(𝔸)` by exponents along the
   positive split component.
   [Exponent decomposition](AdelicAutomorphicExponentDecompositionReduction.md)

## Relation to the outline of the statement

The statement's page lists five steps under "Why it is true". Steps 1–3 and 5 (independence of
the family, standard position, the expansion at regular parameters and subunitarity) are in the
regular labels. Step 4 is the Fréchet reduction. The implemented proof does not use holomorphy
of the continuation on `i𝔞_P^*` (Lapid's Proposition 6): the statement supplies a domain `D`
of holomorphy of the given continuation containing the unitary parameters, and the constant
terms are shown to be meromorphic with the same domain `D`.

## Axioms

`eisensteinUnitaryExponent` depends on `propext`, `Classical.choice` and `Quot.sound` only.
