# Elliptic character rigidity from elliptic trace determination

The module `Langlands.BaseChange.EllipticTraceRigidityReduction` defines
`EllipticTraceRigidityFromDeterminationStatement.{u, uV, uW}` as the implication

`EllipticTraceDeterminationStatement.{u, u, max uV uW} → EllipticTraceRigidityStatement.{u, uV, uW}`.

The theorem `ellipticTraceRigidityFromDetermination.{u, uV, uW}` proves this implication.
The premise says that on positive-rank `GL_n(F)`, a finite linear combination of irreducible
admissible characters vanishing on all regular elliptic tests also vanishes on tests whose
orbital integrals vanish off the regular elliptic set. The conclusion says that if the trace
of `π` is a nonzero multiple of the trace of a supercuspidal `π₀` on all regular elliptic tests
with determinants in an open subgroup `H` of finite index in `Fˣ`, then `π` is equivalent to
`π₀` twisted by a determinant character trivial on `H`. The field `F` has characteristic zero
and is nonarchimedean local. The field universe is `u`, and the carriers of `π` and `π₀` have
independent universes `uV` and `uW`. [Trace determination](EllipticTraceDeterminationStatement.md),
[rigidity](EllipticTraceRigidityStatement.md).

## Proof

Write `tr ρ(f)` for `Character.distribution μ ρ hρ f`, the trace of the admissible
representation `ρ` on a Schwartz–Bruhat test `f`, using the given Haar measure `μ`. Let `c ≠ 0`
be the factor in `tr π(f) = c · tr π₀(f)` on the tests in the rigidity hypothesis.

1. For `n = 0`, `GL_0(F)` is a trivial group. The orbit of a nonzero vector consists of that
   vector alone. By `span_range_orbit_eq_top`, its span is the whole irreducible carrier.
   Both representations have dimension one, so a linear isomorphism intertwines them. Take
   the trivial character of `Fˣ`.
2. For `0 < n`, put `Q = Fˣ/H` and `d = q ∘ det`, where `q : Fˣ → Q` is the quotient map. The
   quotient is finite and discrete. Write `D` for its finite character group, using
   `charFintype`. For each `ψ ∈ D`, the character `ψ ∘ d` has open kernel. The twists
   `T₁ψ = (ψ ∘ d) ⊗ π` and `T₂ψ = (ψ ∘ d) ⊗ π₀` are admissible and irreducible by
   `isAdmissible_twist_iff` and `isIrreducible_twist_iff`.
3. The lemma `sum_distribution_twists` from `EllipticTwistRigidity` computes the sum of the trace of a
   representation twisted by each `ψ ∘ d`. The lemma `Character.distribution_twist_weightedTest`
   evaluates each trace on `Character.weightedTest`, the test `g ↦ ψ(d g) · f g`.
   Orthogonality (`sum_char_apply`) gives the sum of these tests as `|Q|` times
   `ConcordanceLocalization.cutoff` to `{g | d g = 1}`. For every regularly elliptically
   supported `f`, the cut-off is still regularly elliptically supported and is nonzero only
   at elements with determinant in `H`. The trace identity on the cut-off therefore gives
   `∑_ψ tr (T₁ψ)(f) = c · ∑_ψ tr (T₂ψ)(f)`.
4. Index the twists by `J = D ⊕ D`, of universe `u`, with coefficients `1` on the first copy
   and `-c` on the second. Use `universeLiftRepresentation` to lift the carriers from
   `Type uV` and `Type uW` to `Type (max uV uW)`. The representation equivalences
   `universeLiftEquiv` preserve the traces by `Character.distribution_eq_of_equiv`, so the
   resulting combination still vanishes on regularly elliptically supported tests.
5. The admissible Schur lemma `admissibleSchur_centralCharacter` gives central characters
   `ω_j` for the lifted twists and `ω₀` for `π₀`. Central left translates preserve regularly
   elliptic support by `isRegularElliptic_center_mul`. For a fixed test in that class,
   `distribution_leftTranslate_of_scalar` multiplies each trace by `ω_j(z)` on translation
   by a central element `z`. In the private lemma `traceSum_filter_centralCharacter`, the
   resulting identities give a zero `Finsupp.linearCombination` of the central characters.
   Their linear independence (`linearIndependent_monoidHom`) makes the coefficient of
   `ω₀` zero. This is the trace relation for the subfamily `J' = {j : J // ω_j = ω₀}`, which
   still has index universe `u`.
6. The theorem `supercuspidalEllipticPseudoCoefficient.{u, uW, max uV uW}` gives a test `f₀`
   for `π₀`, `ω₀` and `μ`. Its orbital integrals vanish at every regular semisimple element
   outside the regular elliptic set. Apply the trace determination premise to `J'` to get
   that its trace combination vanishes at `f₀`. This test gives trace one on `π₀` and trace
   zero on inequivalent irreducible admissible representations with central character `ω₀`.
   Every representation equivalent to `π₀` has central character `ω₀`, by the private lemma
   `centralCharacter_eq_of_equiv`. Thus the weighted sum at `f₀` gives the identity
   `#{ψ | T₁ψ ≅ π₀} = c · #{ψ | T₂ψ ≅ π₀}` in `ℂ`.
   [Supercuspidal pseudo-coefficient theorem](SupercuspidalEllipticPseudoCoefficient.md).
7. The second count is positive because `T₂ 1 = π₀`, and `c` is nonzero. Thus some `T₁ψ` is
   equivalent to `π₀`. Twist the equivalence by `(ψ ∘ d)⁻¹` via `twistEquiv` and
   `twist_inv_twist`. This gives `π ≅ (χ ∘ det) ⊗ π₀` for `χ = ψ⁻¹ ∘ q`, which is
   trivial on `H`.

## Sources and derived content

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), II.4.8, formulas (1)–(4), printed pp. 90–91, averages over the
characters of the determinant quotient for `H = N_{E/F} Eˣ`. In Lean the finite quotient is
`Fˣ/H` for any open subgroup of finite index, and averaging is an identity of trace
distributions on test functions. The source ID is
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` and the SHA-256 is
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, Corollary 2.10 and Lemma 2.12, printed pp. 18–19, use a twisted
pseudo-coefficient with orbital integrals vanishing off the elliptic set to detect an
elliptic character contribution. The reduction applies the ordinary supercuspidal
pseudo-coefficient to the trace identity after isolating the central character of `π₀`.
The passage from regular elliptic support to evaluation at that test is the trace
determination premise. The source ID is `arthur-clozel-1989-base-change` and the SHA-256 is
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
