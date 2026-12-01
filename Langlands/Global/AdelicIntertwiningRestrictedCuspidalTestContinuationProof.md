# Tested intertwining terms in parameters of `P_I` (proof)

Module `Langlands.Global.AdelicIntertwiningRestrictedCuspidalTestContinuationProof`.

`Langlands.Global.intertwiningRestrictedCuspidalTestContinuation` proves
`Langlands.Global.IntertwiningRestrictedCuspidalTestContinuationStatement.{u}` (module
`Langlands.Global.AdelicEisensteinCuspidalTestIntertwiningReduction`) at an arbitrary universe
`u`, with no hypotheses. Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Statement](AdelicEisensteinCuspidalTestIntertwiningReduction.md)

## What is proved

The setting is a standard parabolic family `𝓕` of a group scheme `G` over a number field `F`,
a maximal compact subgroup `K` of `G(𝔸)` in good position, a closed matrix embedding and a
smoothness datum. Take standard indices `I`, `I'`, `J` with `f : P_{I'} → P_I` and
`f ≫ 𝓕.p I = 𝓕.p I'`. Take a normalizer point `n` with `c : M_J → M_{I'}` presenting an element
of `W(P_{I'}, P_J)`, such that the Weyl element of `n` maps every simple root in `I` to a
positive relative root. Take a retraction `π : P_J → M_J` and `φ'` automorphic on
`U_{I'}(𝔸) M_{I'}(F) \ G(𝔸)`. Write `λ|` for `parameterRestrict f λ`, the restriction of
`λ ∈ X^*(P_I) ⊗ ℂ` to `X^*(P_{I'}) ⊗ ℂ`. Then there are finitely many functions `Φ i` on
`G(𝔸)`, scalar coefficients `coeff i` on `X^*(P_I) ⊗ ℂ` and a set `D` such that

1. every `coeff i` is meromorphic in linear coordinates with domain `D`;
2. every `coeff i` has poles along the hyperplanes of the root forms of `P_I` of the roots of
   `A_I` in `U_I` (`HasRootHyperplanePoles` with `(𝓕.rootPresentation I).unipotentRoots`);
3. for some `R` and every `R`-regular parameter `λ` of `P_I`, every cusp form `ψ` on
   `M_J(F) \ M_J(𝔸)` and every `g ∈ G(𝔸)`, the Levi pairing of the constant term along `U_J` of
   the intertwining term `[M(n, λ|) φ']` with `ψ` equals `∑ i, coeff i λ` times the same
   pairing for the twist of `Φ i` by `weylParameter (𝓕.l I') c π λ|`.

The coefficients are functions of the parameters of `P_I`, and their poles lie on hyperplanes
of root forms of `P_I`, which do not vanish on `X^*(P_I) ⊗ ℂ`. The exact binders and the meaning
of each notion are in the Markdown of the statement module.

## Proof

The proof is a term that applies one Library reduction to one Library theorem. Both names are
in the namespace `Langlands.Global`.

```
intertwiningRestrictedCuspidalTestContinuationReduction
  intertwiningInvertedRootCuspidalTestContinuation
```

1. **Restriction to parameters of `P_I`.**
   `intertwiningRestrictedCuspidalTestContinuationReduction` (module
   `Langlands.Global.AdelicIntertwiningInvertedRootReduction`) proves
   `IntertwiningRestrictedCuspidalTestContinuationReductionStatement.{u}`, the implication
   `IntertwiningInvertedRootCuspidalTestContinuationStatement.{u} →
   IntertwiningRestrictedCuspidalTestContinuationStatement.{u}`. Write `τ = parameterRestrict f`.
   The premise gives functions `Φ i`, coefficients `coeff i` on `X^*(P_{I'}) ⊗ ℂ` with a
   common domain `D` and poles along the roots `β ∈ 𝓕.invertedRoots I' n`, and a bound `R`.
   Every parameter that is `R`-regular for the inverted roots lies in `D` and satisfies the
   tested identity. The reduction keeps `Φ` and `R` and replaces the coefficients.
   - *Change of split component.* An inverted root `β` is a root of `A_{I'}` in `U_{I'}`. Its
     lifts include a positive relative root `χ_β` of the maximal split torus whose transport by
     `n` is not positive. Because `n` maps the simple roots in `I` to positive roots,
     `1 ⊗ χ_β` lies outside the real span of the simple roots in `I`
     (`one_tmul_notMem_span_of_inverted`). So the restriction `σ β = χ_β ∘ f_I` of `χ_β` to
     `A_I` is a root of `A_I` in `U_I` (`restrict_mem_unipotentRoots_of_notMem_span`). The
     root form of `β` composed with `τ` equals the root form of `σ β` on `X^*(P_I) ⊗ ℂ`
     (`rootFunctional_comp_parameterRestrict`). That form is not zero
     (`rootFunctional_ne_zero`).
   - *Pullback of the coefficients.* The coefficients are not composed with `τ` directly. The
     open dense domain `D` may omit a relatively open part of the image of `τ`, and there
     `coeff i ∘ τ` need not be meromorphic. Instead, `exists_comp_linearMap_of_hasRootHyperplanePoles`
     (module `Langlands.Analysis.Meromorphic.RootHyperplaneRestriction`) regularizes each
     `coeff i` in one linear coordinate system and composes the regularization with `τ`. This
     gives `coeff' i` on `X^*(P_I) ⊗ ℂ`, meromorphic in linear coordinates with a domain
     `D' i` and with poles along the pulled-back forms. Moreover
     `coeff' i λ = coeff i (τ λ)` whenever `τ λ ∈ D`. The common domain of the conclusion is
     the finite intersection `⋂ i, D' i`. The pole condition along the roots of `A_I` in
     `U_I` follows from the identity of forms above (`HasRootHyperplanePoles.of_proportional`
     with factor `1`).
   - *The tested identity.* If `λ` is an `R`-regular parameter of `P_I`, then `τ λ` is
     `R`-regular for the inverted roots (`isInvertedRootRegular_parameterRestrict`). So `τ λ`
     lies in `D` and satisfies the identity of the premise. There `coeff i (τ λ) = coeff' i λ`,
     and the twist parameter is `weylParameter (𝓕.l I') c π (τ λ)` on both sides.

   The lemmas on roots and root forms are in the namespace
   `Langlands.Global.StandardParabolicFamily`. `exists_comp_linearMap_of_hasRootHyperplanePoles`
   and `HasRootHyperplanePoles.of_proportional` are in `Langlands.Analysis.Meromorphic`.
   [Restricted continuation](AdelicIntertwiningInvertedRootReduction.md)

2. **Continuation with poles along the inverted roots.**
   `intertwiningInvertedRootCuspidalTestContinuation` (module
   `Langlands.Global.AdelicIntertwiningInvertedRootCuspidalTestContinuationProof`) proves the
   premise `IntertwiningInvertedRootCuspidalTestContinuationStatement.{u}`. The cuspidal tests
   of `[M(n, μ) φ']_{nμ}` are finite sums with coefficients meromorphic in
   `μ ∈ X^*(P_{I'}) ⊗ ℂ` with poles along the hyperplanes of the roots inverted by `n`. The
   identity holds on the whole tube of parameters regular for those roots.
   [Continuation with inverted-root poles](AdelicIntertwiningInvertedRootCuspidalTestContinuationProof.md)

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024) (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`; TeX
  `1911.02342.tex`). §2.2, p. 191 (TeX lines 431–437): the intertwining integral converges when
  `⟨Re λ, α^∨⟩ ≫ 0` for the roots `α > 0` with `wα < 0`. Theorem 2.3 (3), p. 191 (TeX lines
  458–460): meromorphic continuation of `M(w, λ)`. §8.6, pp. 225–226 (TeX lines 3517–3523): the
  singularities of `M(w, λ)` lie on hyperplanes `⟨λ, β^∨⟩ = c` in the parameters of the source
  parabolic, here `P_{I'}`, with `β` a root of that parabolic, `β > 0` and `wβ < 0`. Suppose `w`
  maps the simple roots in `I` to positive roots. Then a positive lift of such a `β` to the
  maximal split torus, inverted by `w`, lies outside the span of the simple roots in `I`. Its
  restriction to `A_I` is a root of `A_I` in `U_I`. On the restricted parameters `λ|`,
  `λ ∈ X^*(P_I) ⊗ ℂ`, the form of `β` is the root form of that root, which is not zero. This
  places the poles on root hyperplanes of `P_I`.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995)
  (`moeglin-waldspurger-1995-spectral-decomposition`). II.1.6, Proposition (iv), p. 88:
  convergence of the intertwining integral when `⟨Re λ, α^∨⟩` is large for the positive roots
  `α` with `wα < 0`.

The sources prove the continuation of `M(w, λ)` as an operator. The statement proved here is
its consequence for the cusp-form tests of the constant term along `U_J`, restricted to the
parameters of `P_I`.
