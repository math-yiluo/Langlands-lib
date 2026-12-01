# Tested intertwining terms with poles along the inverted roots (proof)

Module `Langlands.Global.AdelicIntertwiningInvertedRootCuspidalTestContinuationProof`.

`Langlands.Global.intertwiningInvertedRootCuspidalTestContinuation` proves
`Langlands.Global.IntertwiningInvertedRootCuspidalTestContinuationStatement.{u}` (module
`Langlands.Global.AdelicIntertwiningInvertedRootStatement`) at an arbitrary universe `u`, with
no hypotheses. Lean reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Statement](AdelicIntertwiningInvertedRootStatement.md)

## What is proved

The setting is a standard parabolic family `𝓕` of a group scheme `G` over a number field `F`,
a maximal compact subgroup `K` of `G(𝔸)` in good position, a closed matrix embedding and a
smoothness datum. For standard indices `I'`, `J`, a normalizer point `n` with
`c : M_J → M_{I'}` presenting an element of `W(P_{I'}, P_J)`, a retraction `π : P_J → M_J`
and `φ'` automorphic on `U_{I'}(𝔸) M_{I'}(F) \ G(𝔸)`, there are finitely many functions `Φ i`
on `G(𝔸)`, scalar coefficients `coeff i` on `X^*(P_{I'}) ⊗ ℂ` and a set `D` such that

1. every `coeff i` is meromorphic in linear coordinates with domain `D`;
2. every `coeff i` has poles along the hyperplanes of the root forms of the roots
   `β ∈ 𝓕.invertedRoots I' n`, the roots `β > 0` of `A_{I'}` in `U_{I'}` with `nβ < 0`;
3. for some `R`, every `μ` that is `R`-regular for the inverted roots
   (`𝓕.IsInvertedRootRegular I' n R μ`) lies in `D`, and for every cusp form `ψ` on
   `M_J(F) \ M_J(𝔸)` and every `g ∈ G(𝔸)` the Levi pairing of the constant term along `U_J` of
   the intertwining term `[M(n, μ) φ']_{nμ}` with `ψ` equals
   `∑ i, coeff i μ` times the same pairing for the twist `[Φ i]_{nμ}`.

The exact binders and the meaning of each notion are in the Markdown of the statement module.

## Proof

The proof is a term that applies two Library reductions to three Library theorems. It contains
no other argument. All names are in the namespace `Langlands.Global`.

```
intertwiningInvertedRootTubeReduction
  (intertwiningInvertedRootExpansion_of_inputs intertwiningMeromorphicContinuation
    intertwiningCocycle)
  intertwiningInvertedRootIntegrability
```

1. **Tube reduction.** `intertwiningInvertedRootTubeReduction` (module
   `Langlands.Global.AdelicIntertwiningInvertedRootTubeReduction`) proves
   `IntertwiningInvertedRootTubeReductionStatement.{u}`, the implication
   `IntertwiningInvertedRootExpansionStatement.{u} →
   IntertwiningInvertedRootIntegrabilityStatement.{u} →
   IntertwiningInvertedRootCuspidalTestContinuationStatement.{u}`. From an expansion of the
   operator `M(n, μ) φ'` with inverted-root poles that holds on the regular region, and from
   convergence of the intertwining integral on the tube of the inverted roots, it obtains the
   tested expansion on the whole tube. The operator is holomorphic on the tube, which is open
   and convex in every linear chart. The identity theorem carries the expansion from the
   regular region to the tube. The cusp-form tests are linear by the rapid decay of cusp forms.
   [Tube reduction](AdelicIntertwiningInvertedRootTubeReduction.md)

2. **Inverted-root expansion.** `intertwiningInvertedRootExpansion_of_inputs` (module
   `Langlands.Global.AdelicIntertwiningInvertedRootExpansionAssembly`) proves
   `IntertwiningInvertedRootExpansionAssemblyStatement.{u}`, the implication
   `IntertwiningMeromorphicContinuationStatement.{u} → IntertwiningCocycleStatement.{u} →
   IntertwiningInvertedRootExpansionStatement.{u}`. It decomposes the Weyl element into
   elementary steps whose step roots pull back to inverted roots
   (`intertwiningInvertedElementaryChain`). Each step operator is invariant under the kernel of
   one root form, so its coefficients have poles only along that root's hyperplanes. The
   cocycle relation multiplies the steps back together.
   [Inverted-root expansion](AdelicIntertwiningInvertedRootExpansionAssembly.md)

   Its two premises are supplied by:
   - `intertwiningMeromorphicContinuation` (module
     `Langlands.Global.AdelicIntertwiningContinuationProof`), which proves
     `IntertwiningMeromorphicContinuationStatement.{u}`, the finite expansion of `M(w, λ)φ` in
     automorphic forms with meromorphic coefficients (Bernstein–Lapid, Theorem 2.3 (3)).
     [Continuation of intertwining operators](AdelicIntertwiningContinuationProof.md)
   - `intertwiningCocycle` (module `Langlands.Global.AdelicIntertwiningCocycleProof`), which
     proves `IntertwiningCocycleStatement.{u}`, the relation `M(w'w, λ) = M(w', wλ) M(w, λ)` of
     the continued operators (Bernstein–Lapid, Theorem 2.3 (5)).
     [Cocycle relation](AdelicIntertwiningCocycleProof.md)

3. **Convergence on the tube.** `intertwiningInvertedRootIntegrability` (module
   `Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityProof`) proves
   `IntertwiningInvertedRootIntegrabilityStatement.{u}`. For some bound `R`, the intertwining
   integrand is integrable for every `g` and every parameter that is `R`-regular for the
   inverted roots. It bounds the integrand at such a parameter by a multiple of the integrand at
   one fixed parameter of the reflected regular region.
   [Convergence on the inverted-root tube](AdelicIntertwiningInvertedRootIntegrabilityProof.md)

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024) (`bernstein-lapid-2024-meromorphic-continuation-eisenstein`, journal
  PDF SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`; TeX
  `1911.02342.tex`). §2.2, p. 191 (TeX lines 431–437): the intertwining integral converges when
  `⟨Re λ, α^∨⟩ ≫ 0` for the roots `α > 0` with `wα < 0` only. Theorem 2.3 (3) and (5), p. 191
  (TeX lines 444–469): meromorphic continuation and the cocycle relation. §8.6, pp. 225–226
  (TeX lines 3517–3523): an elementary symmetry `s_α` gives an operator depending only on
  `⟨λ, α^∨⟩`. Decomposing `w` into elementary symmetries, the singularities of `M(w, λ)` lie on
  hyperplanes `⟨λ, β^∨⟩ = c` with `β > 0` and `wβ < 0`.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series* (1995)
  (`moeglin-waldspurger-1995-spectral-decomposition`, chapter file
  `06.1_pp_78_100_Definitions.pdf`, SHA-256
  `948dbfd356c2f068c1dc793a52e4c700334eb5236b740f1c775da535b747111c`). II.1.6, Remark and
  Proposition (iv), pp. 87–89: absolute and locally uniform convergence of the intertwining
  integral when `⟨Re λ, α^∨⟩` is large for the positive roots `α` with `wα < 0`. I.2.18: rapid
  decay of cusp forms.

The sources prove the continuation of `M(w, λ)` as an operator. The statement proved here is its
consequence for the cusp-form tests of the constant term along `U_J`. The three steps above
follow the sources: convergence on the tube of the inverted roots, poles from the elementary
decomposition, and the identity theorem on the convex tube.
