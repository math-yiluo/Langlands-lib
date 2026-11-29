# Inverted-root expansion of intertwining operators

Module `Langlands.Global.AdelicIntertwiningInvertedRootExpansionStatement`.

## Statement

`Langlands.Global.IntertwiningInvertedRootExpansionStatement` is the following proposition. The
setting is that of `IntertwiningInvertedRootCuspidalTestContinuationStatement`: a number field
`F`, a group scheme `G` with a standard parabolic family `𝓕` (maximal split torus, generic
cocharacter, standard parabolics `P_J = M_J U_J` with split components `A_J`), a maximal compact
subgroup `K` of `G(𝔸)` with `P_∅(𝔸) K = G(𝔸)` whose intersection with every standard Levi
`M_J(𝔸)` is maximal compact, a closed matrix embedding `rho` and a smoothness datum `hsmooth`.
Let `I'`, `J` be standard indices, `n` a rational point normalizing the maximal split torus and
`c : M_J → M_{I'}` such that `(n, c)` presents an element of `W(P_{I'}, P_J)`
(`IsWeylConjugation`), let `π : P_J → M_J` be a retraction of the Levi, and let `φ'` be
automorphic on `U_{I'}(𝔸) M_{I'}(F) \ G(𝔸)` (`𝓕.IsAutomorphicOn … I' φ'`). Then there exist

- finitely many functions `Φ i` on `G(𝔸)`, each automorphic on `U_J(𝔸) M_J(F) \ G(𝔸)`
  (`𝓕.IsAutomorphicOn … J (Φ i)`);
- scalar functions `coeff i` on `X^*(P_{I'}) ⊗ ℂ`, meromorphic in linear coordinates with one
  domain `D` (`IsMeromorphicInCoordinatesOn (coeff i) D`);
- such that every `coeff i` has poles along the hyperplanes of the root forms
  `μ ↦ B(μ|_{A_{I'}}, β)` of the roots `β ∈ 𝓕.invertedRoots I' n`
  (`HasRootHyperplanePoles … (𝓕.invertedRoots I' n) (coeff i) D`): near every point `μ₀`, in
  every linear chart, a power of a finite product of the forms `μ ↦ B(μ - μ₀, β)`, `β` inverted,
  times `coeff i` agrees on `D` with a holomorphic function;
- and a bound `R` such that for every `μ` with `R < B(Re μ|_{A_{I'}}, α)` for all roots `α` of
  `A_{I'}` in `U_{I'}` (`IsRegularParameter`) and every `g ∈ G(𝔸)`,
  `M(n, μ) φ' (g) = ∑ i, coeff i μ * Φ i g`.

Here `M(n, μ) φ' (g) = m_{P_J}(g)^{-nμ} ∫ φ'_μ(n⁻¹ v g) dv` is
`IsIwasawaCompact.intertwiningOperator` for the Iwasawa compacts of `P_{I'}` and `P_J` induced
by `K`, with `nμ = weylParameter (𝓕.l I') c π μ`; the integral is over
`(U_J(F) ∩ n U_{I'}(𝔸) n⁻¹) \ U_J(𝔸)`. The inverted roots
(`StandardParabolicFamily.invertedRoots`) are the roots `β` of `A_{I'}` in `U_{I'}` that are
restrictions of a positive relative root `χ` of the maximal split torus with `n · χ` not
positive.

## Sources and derivation

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer. Math. Soc. 37
(2024): Theorem 2.3 (3) and (6), p. 191 (TeX `1911.02342.tex` lines 444–469), and §8.6,
pp. 225–226 (TeX lines 3517–3523). Theorem 2.3 (3) says that for `w ∈ W(P, Q)` the map
`λ ↦ M(w, λ) φ` takes values in a finite-dimensional space of automorphic forms on
`U_Q(𝔸) M_Q(F) \ G(𝔸)` and continues meromorphically to `X^*(P) ⊗ ℂ`; §8.6 shows, by decomposing
`w` into elementary symmetries and using the multiplicativity of intertwining operators, that
the singularities of `M(w, λ)` are of the form `⟨λ, β^∨⟩ = c` with `β ∈ Φ_P` and `wβ < 0`.

The statement takes `P = P_{I'}`, `Q = P_J` and `w = n`. Writing `M(n, μ) φ'` in a basis `Φ i`
of the finite-dimensional space gives meromorphic coefficients whose singularities lie along the
hyperplanes `⟨μ, β^∨⟩ = c` of the roots `β` of `A_{I'}` in `U_{I'}` with `nβ < 0`. These are the
inverted roots: a lift `χ` of `β` with `n · χ` negative restricts under `n` to `nβ`, and
conversely. The Library's root form `B(μ|_{A_{I'}}, β)`, for the Weyl-induced positive form `B`,
is a nonzero multiple of `⟨μ, β^∨⟩`, so it has the same hyperplanes. The statement asserts the
existence of one such expansion; the agreement with the operator is required on the region where
`Re μ` is sufficiently regular for all roots of `A_{I'}` in `U_{I'}`, where the integral
converges (§2.2).
