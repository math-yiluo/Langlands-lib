# Proof of the functional equation of Eisenstein series

Module `Langlands.Global.AdelicEisensteinFunctionalEquationProof` proves
`Langlands.Global.EisensteinFunctionalEquationStatement.{u}` (module
`Langlands.Global.AdelicEisensteinFunctionalEquationStatement`) at an arbitrary universe `u`, as
the theorem `Langlands.Global.eisensteinFunctionalEquation`. The theorem has no hypothesis. Lean
reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

For parabolics `P = MU` and `Q = M'V` of a connected reductive group over a number field, a
Weyl conjugation `(w, c)` of their Levi components and a maximal compact subgroup `K` with
`P(𝔸)K = Q(𝔸)K = G(𝔸)`, the statement says: whenever scalar meromorphic functions `EP`,
`coeff i` and `EQ i` agree with the convergent Eisenstein series of `φ`, the convergent
intertwining integral `M(w, λ)φ = ∑ i, coeff i λ · ψ i` and the convergent Eisenstein series of
the `ψ i` on the respective regular regions, then

`EP λ g = ∑ i, coeff i λ * EQ i (wλ) g`

at every point where all of them are holomorphic. The exact hypotheses are in the Markdown of
the statement module.

## Source

J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
Math. Soc. 37 (2024), 187–234 (literature id
`bernstein-lapid-2024-meromorphic-continuation-eisenstein`):

- Theorem 2.3 (4), p. 191: `E(M(w, λ)φ, wλ) = E(φ, λ)` for `w ∈ W(P, Q)`;
- §8.6, p. 225: the proof. Where `⟨Re wλ, α^∨⟩ ≫ 0` for the simple roots `α` of `Q`, both sides
  are automorphic forms with the same leading cuspidal components (Proposition 6.9, Lemma 6.8
  and formula (6.20)), hence equal by Theorem 6.3; the identity then extends by meromorphic
  continuation;
- Theorem 2.3 (1), p. 191, and §8.3–8.4, pp. 223–224: the meromorphic continuation of
  `E(φ, λ)`, which the proof of (4) uses for the left side.

The corresponding result in C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and
Eisenstein series* (1995) (literature id `moeglin-waldspurger-1995-spectral-decomposition`), is
IV.1.10.

## Proof

The module contains no argument of its own: the theorem is a composition of theorems of the
Library, each applied at universe `u`. The composition follows Bernstein–Lapid §8.6, with two
additions that the general data of the statement require: the comparison is first made for one
standard family of parabolics with `K` in good position and for finite families of inducing
functions, and it is then transported to arbitrary `P`, `Q`, root presentations and `K`. The
steps, in the order of the Lean proof, are as follows.

1. **Exponents and cuspidal projections.** `parabolicHarishChandraFiniteness` (Harish-Chandra's
   finiteness theorem on parabolic quotients) gives `AutomorphicExponentDecompositionStatement`
   through `automorphicExponentDecomposition_of_parabolicHarishChandraFiniteness`: an
   automorphic function on `U_Q(𝔸)M_Q(F) \ G(𝔸)` is a finite sum of automorphic functions with
   generalized exponents (Bernstein–Lapid §6.3). Then
   `cuspidalProjectionDecompositionReduction`, applied to `constantTermAutomorphy`,
   `cuspidalProjectionExistence`, `parabolicCuspidalVanishing` and the exponent decomposition,
   gives `CuspidalProjectionDecompositionStatement`: the constant terms of automorphic functions
   have cuspidal projections, determined by the pairings with Levi cusp forms on the norm-one
   quotient, and these decompose by exponents (§6.2–6.3).

2. **The cuspidal test expansion in the region of convergence.**
   `convergentCuspidalTestExpansionReduction`, applied to `constantTermAutomorphy`, the exponent
   decomposition and `leviCuspFormRapidDecay`, gives
   `ConvergentCuspidalTestExpansionStatement`, the scalar form of formula (6.20): for regular
   `λ` the pairing of a constant term of `E(φ, λ)` with a Levi cusp form is the pairing of the
   corresponding constant term of the twisted intertwining integral plus terms with competing
   Weyl exponents.

3. **Meromorphic continuation of the Eisenstein series.** `parameterTwistCenterFinite` and
   `parameterTwistAutomorphy_of_centerFinite` give `ParameterTwistAutomorphyStatement`: the
   twist `φ_λ = φ · m_P^λ` of an automorphic form on a standard parabolic quotient is
   automorphic (§2.2). `eisensteinCuspidalTestSystem_of`, applied to `eisensteinStandardization`,
   `eisensteinUniformCuspidalExpansion`, `eisensteinRegularUniqueness`, the projection
   decomposition of step 1, `leviCuspFormPairingMajorant` and the twist automorphy, gives
   `EisensteinCuspidalTestSystemStatement`, the cuspidal equations (8.2b) of the characterizing
   system of `E(φ, λ)`. Together with `inducedHarishChandraEquations` (the equations (8.2a),
   Lemma 8.3), `eisensteinMeromorphicContinuation_of_induced_of_cuspidalTests` gives
   `EisensteinMeromorphicContinuationStatement`, Theorem 2.3 (1).

4. **The comparison for standard data.** `standardEisensteinFamilyComparisonReduction`, applied
   to the continuation of step 3, `leadingCuspidalInjectivity` (Theorem 6.3), the test expansion
   of step 2, the projection decomposition of step 1 and `leviCuspFormPairingMajorant`, gives
   `StandardEisensteinFamilyComparisonStatement`. This is the argument of §8.6 for standard
   parabolics `P_I`, `P_Q` of one standard family, a normalizer representative of `w` matching
   the simple roots of the two Levis, and `K` in good position (§2.1): for a finite family
   `φ_v` with coefficients `b_v`, if `EP` continues `∑ b_v E(φ_v, λ)` and
   `∑ b_v M(w, λ)φ_v = ∑ coeff i λ · ψ i` on a regular region, then on a nonempty open set of
   parameters, where `wλ` is regular for `Q`, `EP λ` equals the convergent series
   `∑ coeff i λ · E(ψ i, wλ)`. Both sides are automorphic there and have the same leading
   cuspidal components.

5. **Passage to arbitrary data.** `eisensteinRegularComparisonPassage`, applied to
   `Langlands.Geometry.Building.bruhatTitsAvailability`, the comparison of step 4 and
   `rootPresentationRegularityComparison`, gives
   `EisensteinFunctionalEquationRegularComparisonStatement`: the same comparison on a nonempty
   open patch for the data of the target statement. The passage conjugates `P` and `Q` into one
   standard family, changes the representative of `w`, and replaces `K` by a compact in good
   position, whose existence uses the Bruhat–Tits data; the change of compact turns one
   inducing function into a finite family, which is why step 4 is stated for families. The
   regularity comparison relates the regular regions of two root presentations of one
   parabolic, which may use different maximal split tori.

6. **Continuation from the patch.** `eisensteinFunctionalEquationRegularComparisonReduction`
   derives the target from the comparison of step 5. For the supplied continuations `EQ i` it
   requests a patch on which every `EQ i (wλ)` is the convergent series of `ψ i`, so that the
   identity `EP λ g = ∑ i, coeff i λ * EQ i (wλ) g` holds on the patch, and then extends it to
   all `λ ∈ DP ∩ D` with `wλ ∈ DQ` by the identity theorem for functions meromorphic in linear
   coordinates.

The arguments of the individual steps are in the Markdown of the modules that prove the cited
theorems.
