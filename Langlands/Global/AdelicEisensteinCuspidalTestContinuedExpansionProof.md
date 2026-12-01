# Continued cuspidal-test expansions of Eisenstein series (proof)

Module `Langlands.Global.AdelicEisensteinCuspidalTestContinuedExpansionProof`.

`Langlands.Global.eisensteinCuspidalTestContinuedExpansion` proves
`Langlands.Global.EisensteinCuspidalTestContinuedExpansionStatement.{u}` (module
`Langlands.Global.AdelicEisensteinCuspidalTestRootHyperplaneReduction`) at an arbitrary universe
`u`, with no hypotheses. Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Statement](AdelicEisensteinCuspidalTestRootHyperplaneReduction.md)

## What is proved

The setting is that of `EisensteinCuspidalTestRootHyperplaneStatement`: `G` connected reductive
over a number field `F`, a parabolic `p : P → G`, not necessarily standard, presented by
`r : ParabolicRootPresentation p l a`, a standard parabolic family `𝓕`, a maximal compact
subgroup `K` of `G(𝔸)` with `P(𝔸) K = G(𝔸)` and in good position for `𝓕`, a closed matrix
embedding `rho`, and `φ` automorphic on `U(𝔸) M(F) \ G(𝔸)`. For every standard index `J` (with a
proof `hKJ` that `K` is Iwasawa for `P_J`) there are `k : ℕ`, functions `Φ i` on `G(𝔸)`, complex
linear maps `L i : X^*(P) ⊗ ℂ → X^*(P_J) ⊗ ℂ`, scalar functions `c i` on `X^*(P) ⊗ ℂ` and a set
`D` such that

1. every `c i` is meromorphic in linear coordinates with domain `D`
   (`IsMeromorphicInCoordinatesOn (c i) D`);
2. every `c i` has poles along the hyperplanes of the root forms of the roots of `A` in the
   unipotent radical of `P`:
   `HasRootHyperplanePoles (r.rootFunctional hA hT) r.unipotentRoots (c i) D`;
3. there is `R` such that for every `R`-regular `λ` (`r.IsRegularParameter hA hT R λ`), every cusp
   form `ψ` on `M_J(F) \ M_J(𝔸)` and every `g ∈ G(𝔸)`,

   `𝓕.leviPairing J (𝓕.constantTerm J (hK.eisensteinSeries φ λ)) g ψ =
     ∑ i, c i λ * 𝓕.leviPairing J (𝓕.constantTerm J (hKJ.parameterTwist (Φ i) (L i λ))) g ψ`.

The left side is the norm-one Levi pairing of the constant term along `P_J` of the convergent
Eisenstein series `E_P(φ, λ)` with `ψ`; on the right, `hKJ.parameterTwist Φ μ` is the twist
`[Φ]_μ` by the Iwasawa height of `P_J` for `K`. The exact binders and the meaning of each notion
are in the Markdown of the statement module.

## Proof

The proof is a term that applies two Library reductions to three Library theorems. It contains
no other argument. All names are in the namespace `Langlands.Global`.

```
eisensteinCuspidalTestContinuedExpansionReduction eisensteinCuspidalTestStandardization
  eisensteinCuspidalTestIntertwiningExpansion
  (intertwiningRestrictedCuspidalTestContinuationReduction
    intertwiningInvertedRootCuspidalTestContinuation)
```

1. **The outer reduction.** `eisensteinCuspidalTestContinuedExpansionReduction` (module
   `Langlands.Global.AdelicEisensteinCuspidalTestStandardizationReduction`) proves
   `EisensteinCuspidalTestContinuedExpansionReductionStatement.{u}`, the implication
   `EisensteinCuspidalTestStandardizationStatement.{u} →
   EisensteinCuspidalTestIntertwiningExpansionStatement.{u} →
   IntertwiningRestrictedCuspidalTestContinuationStatement.{u} →
   EisensteinCuspidalTestContinuedExpansionStatement.{u}`. It composes two steps.
   - `eisensteinCuspidalTestStandardExpansionReduction` (module
     `Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningReduction`) proves the expansion
     for a standard parabolic `P_I`. The tested formula (6.18) writes the test of
     `C_J E_{P_I}(φ, λ)` as a finite sum of tests of intertwining terms
     `[M(n, λ|) φ'_t]_{n λ|}`. The restricted continuation expands each of them. The terms are
     indexed by a finite sigma type, the domain is the finite intersection of the domains, which
     is open and dense in coordinates, and the bound is `max R₀ 0 + ∑ t, |R t|`
     (`le_max_zero_add_sum_abs`).
   - `eisensteinCuspidalTestContinuedExpansionStandardizationReduction` (same module as the outer
     reduction) passes from `P` to a standard conjugate `P_I` along a linear isomorphism `iota` of
     parameter spaces. It multiplies the coefficients of the standard expansion, composed with
     `iota`, by the entire coefficients of the standardization. It pulls the root-hyperplane
     poles back along `iota` with `HasRootHyperplanePoles.comp_linearEquiv_of_proportional`,
     using that every root form of `P_I` composed with `iota` is a nonzero multiple of a root
     form of `r`. It intersects the pulled-back domains and adds the bounds as in the previous
     step.
   [Reductions](AdelicEisensteinCuspidalTestStandardizationReduction.md),
   [standard expansion](AdelicEisensteinCuspidalTestIntertwiningReduction.md)

2. **Standardization.** `eisensteinCuspidalTestStandardization` (module
   `Langlands.Global.AdelicEisensteinCuspidalTestStandardizationProof`) proves
   `EisensteinCuspidalTestStandardizationStatement.{u}`. A rational point `s` conjugates `P` onto
   a standard `P_I`. Then `E_P(φ, λ) = e^{-⟨λ, H'(s)⟩} E_{P_I}(φ(s⁻¹ ·), iota λ)` for every `λ`,
   where `H'` is the height of `s P s⁻¹` for `K` and `iota` is restriction of characters along
   the identification of `P_I` with `P`. Regularity and the root forms are transported along
   `iota` up to positive factors.
   [Standardization](AdelicEisensteinCuspidalTestStandardizationProof.md)

3. **Tested (6.18).** `eisensteinCuspidalTestIntertwiningExpansion` (module
   `Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningExpansionProof`) proves
   `EisensteinCuspidalTestIntertwiningExpansionStatement.{u}`, the form of (6.18) tested against
   cusp forms. In the range of convergence it writes the full constant term
   `C_J E_{P_I}(φ, λ)` as a sum over the Bruhat pieces, as in (6.17). The tests against cusp
   forms of `M_J` of the pieces whose target is a proper parabolic of `P_J` vanish. The pieces with
   full target contribute the tests of the intertwining terms.
   [Tested (6.18)](AdelicEisensteinCuspidalTestIntertwiningExpansionProof.md)

4. **Restricted continuation.** `intertwiningRestrictedCuspidalTestContinuationReduction` (module
   `Langlands.Global.AdelicIntertwiningInvertedRootReduction`) proves the implication
   `IntertwiningInvertedRootCuspidalTestContinuationStatement.{u} →
   IntertwiningRestrictedCuspidalTestContinuationStatement.{u}`. Write
   `τ = parameterRestrict f : X^*(P_I) ⊗ ℂ → X^*(P_{I'}) ⊗ ℂ` for the restriction `λ ↦ λ|`.
   When `w` is positive on `I`, every root inverted by `w` lies in `U_I`. The root form of such a
   root composed with `τ` is the root form of a root of `A_I` in `U_I`
   (`rootFunctional_comp_parameterRestrict`), and it is not zero (`rootFunctional_ne_zero`).
   The coefficients are not composed with `τ` directly: off its domain `D` a coefficient of the
   inverted-root continuation is arbitrary, and `τ` may map a whole open set outside `D`.
   `exists_comp_linearMap_of_hasRootHyperplanePoles` (module
   `Langlands.Analysis.Meromorphic.RootHyperplaneRestriction`) first replaces each coefficient by
   its regularization in one linear coordinate system and then composes it with `τ`. The result
   `coeff' i` is meromorphic in coordinates on `X^*(P_I) ⊗ ℂ` with poles along the root
   hyperplanes of `P_I`, and `coeff' i λ = coeff i (τ λ)` whenever `τ λ ∈ D`
   (`exists_restrict_invertedRootCoefficients`). Restricted `R`-regular parameters are regular
   for the inverted roots (`isInvertedRootRegular_parameterRestrict`). The premise places such
   parameters in `D`, so the expansion with `coeff'` agrees with the expansion of the premise
   there.
   [Restriction](AdelicIntertwiningInvertedRootReduction.md)

   Its premise is `intertwiningInvertedRootCuspidalTestContinuation` (module
   `Langlands.Global.AdelicIntertwiningInvertedRootCuspidalTestContinuationProof`). It proves the
   continuation of the tests of `[M(n, μ) φ']_{nμ}` in `μ ∈ X^*(P_{I'}) ⊗ ℂ`, with poles along
   the hyperplanes of the inverted roots and agreement with the convergent integral on the tube
   of parameters regular for the inverted roots.
   [Inverted-root continuation](AdelicIntertwiningInvertedRootCuspidalTestContinuationProof.md)

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234 (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`,
  journal PDF SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`; TeX
  `1911.02342.tex`).
  - §6.10, Lemma, p. 208 (TeX lines 1724–1760), in the range of convergence. (6.17) is the
    formula for the full constant term,
    `C_{G,Q} E(φ, λ) = ∑_{w ∈ _Q W_P} E^Q(M(w, λ) C_{P,P_w} φ, wλ)`. (6.18) is the formula for its
    cuspidal component,
    `C^cusp_{G,Q} E(φ, λ) = ∑_{w ∈ W^{⊃Q}(P)} [M(w, λ) C^cusp_{P,P_w} φ]_{wλ}`, which keeps only the
    Weyl elements with full target.
  - §6.2, (6.8), p. 202: the cuspidal component along `Q` is determined by its pairings with
    cusp forms on `M_Q(F) \ M_Q(𝔸)^1`. So the tests of `C_{G,Q} E(φ, λ)` against cusp forms are
    those of `C^cusp_{G,Q} E(φ, λ)`, and (6.18) gives the tested identity.
  - §6.7, pp. 206–207 (TeX lines 1626–1665): the elements `w ∈ W^{⊃Q}(P)` satisfy `wα > 0` for
    the simple roots `α` of `M_P`, so they map the positive roots of `M_P` to positive roots.
  - Theorem 2.3 (3), p. 191 (TeX lines 444–500), with §8.5 (TeX lines 3417–3493): meromorphic
    continuation of `M(w, λ)`.
  - §8.6, pp. 225–226 (TeX lines 3495–3530): the singularities of `M(w, λ)` lie along the
    hyperplanes `⟨λ, β^∨⟩ = c` of the roots `β > 0` with `wβ < 0`, and by (6.18) the
    singularities of `E(φ, λ)` lie along root hyperplanes.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995)
  (`moeglin-waldspurger-1995-spectral-decomposition`): II.1.6 (iv), convergence of the
  intertwining integral; II.1.7, the constant term of Eisenstein series; I.2.18, rapid decay of
  cusp forms.

The sources work with standard parabolics and state (6.18) for the cuspidal component of the
constant term. The statement proved here is the identity of its pairings with cusp forms of
`M_J`, obtained through (6.8), for an arbitrary presented parabolic. The proof follows the route
of the sources through the Library results above: passage to a standard parabolic by rational
conjugation, the tested (6.18), and the continuation of each intertwining term with poles along
the roots it inverts (§8.6). By the positivity of §6.7, these roots lie in the unipotent radical
of the standard parabolic, and on restricted parameters their forms are root forms of its split
component.
