# Algebraic irreducibility of the finite vectors of an irreducible cuspidal subspace

This module proves `AdelicL2CuspidalAlgebraicIrreducibilityStatement`:

```
theorem adelicL2CuspidalAlgebraicIrreducibility :
    AdelicL2CuspidalAlgebraicIrreducibilityStatement
```

It first proves the statement from two further statements, which enter as explicit
hypotheses,

```
theorem adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage
    (hgen : Langlands.Geometry.Manifold.OneParameterSubgroupGenerationStatement.{0, 0})
    (hcov : InfiniteAdelicCompactComponentCoverageStatement.{0}) :
    AdelicL2CuspidalAlgebraicIrreducibilityStatement
```

and then applies this theorem to
`Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}` and
`infiniteAdelicCompactComponentCoverage.{0}`, which prove the two statements.

- `OneParameterSubgroupGenerationStatement` says that in a finite-dimensional real Lie
  group the values of the smooth one-parameter subgroups generate the identity
  component. It is used for the real Lie group `G(F_∞)` with the charted space structure
  `smoothChartedSpace F G hsmooth` modelled on `smoothModel F d`.
- `InfiniteAdelicCompactComponentCoverageStatement` says that a maximal compact subgroup
  of `G(F_∞)` meets every connected component of `G(F_∞)`, so that
  `G(F_∞) = K_∞ G(F_∞)⁰`.

The proof combines them with the closure recovery theorem
`adelicL2CuspidalClosureRecovery`, finite-vector smoothness
`adelicL2FiniteVectorSmoothness`, the bounded infinitesimal intertwining theorem
`adelicL2BoundedInfinitesimalIntertwining` and the two lemmas of
`AdelicL2OneParameterCommutation`: `starProjection_apply_comm_of_adjoint_invariant` (an
orthogonal projection commutes with an operator that, with its adjoint, preserves the
projected subspace) and `canonicalL2Commute_of_oneParameter` (commutation with `K_∞`,
`G(𝔸_f)` and the smooth one-parameter subgroups of `G(F_∞)` on an invariant subspace
implies commutation with `G(𝔸_F)`, given generation and coverage).

## The proof

Fix the data of the statement and a subspace `M` of finite vectors of `V`, stable under
`K_∞`, under `G(𝔸_f)` and under the real Lie derivatives. Let `W` be the closure of `M`
in `L²([G])` and `P` the orthogonal projection onto `W` (`Submodule.starProjection`;
`W` is complete since it is closed). Since `V` is closed and contains `M`, `W ≤ V`.

**Commutation with `K_∞` and `G(𝔸_f)`.** Each `R(g)` is unitary
(`inner_canonicalL2RightAction`), so `⟪R(g) x, y⟫ = ⟪x, R(g⁻¹) y⟫`. For `g` in `K_∞` or
in `G(𝔸_f)`, both `R(g)` and `R(g⁻¹)` preserve `M`, hence, by continuity, its closure `W`.
The projection lemma `starProjection_apply_comm_of_adjoint_invariant` gives
`P R(g) = R(g) P` on all of `L²([G])`.

**Projections of finite vectors lie in `M`.** By `adelicL2CuspidalClosureRecovery`,
the finite vectors of `W` are exactly `M`. Let `y` be a finite vector of `V`. Then
`P y ∈ W`, and `P y` is again a finite
vector: the span of its `K_∞`-translates is the image under `P` of the span of the
`K_∞`-translates of `y`, hence finite-dimensional, and an open subgroup of `G(𝔸_f)` fixing
`y` fixes `P y`. So `P y ∈ M`.

**The weak Lie relation.** Finite vectors of `V` are smooth vectors for the action `π` of
`G(F_∞)` (`Langlands.Global.adelicL2FiniteVectorSmoothness`), and since `π` is unitary,
`Langlands.Archimedean.SmoothFunctionalOrbit.inner_lieDerivative_eq_neg` gives
`⟪x, X y⟫ = -⟪X x, y⟫` for finite vectors `x`, `y` of `V` and `X` in `smoothModel F d`,
where `X` stands for `lieDerivative I π X`. Write `a = P x` and `b = P y`; they lie in
`M`, so `X a` and `X b` lie in `M ⊆ W` and are fixed by `P`. Using that `P` is
self-adjoint and the skew identity for the pairs `(x, b)`, `(a, b)` and `(a, y)`,

```
⟪P (X x), y⟫ = ⟪X x, b⟫ = -⟪x, X b⟫ = -⟪a, X b⟫ = ⟪X a, b⟫ = ⟪X a, y⟫ = -⟪a, X y⟫,
```

that is, `⟪P (X x), y⟫ + ⟪P x, X y⟫ = 0`. In Lean this is a `linear_combination` of the
six equalities above.

**Commutation with `G(𝔸_F)`.** The operator `P` maps `L²([G])` into `W ≤ V`, so
`Langlands.Global.adelicL2BoundedInfinitesimalIntertwining`, applied with both closed
subspaces equal to `V`, with the bounded operator `P` and with the weak Lie relation,
gives `P π(c(t)) x = π(c(t)) P x` for every smooth one-parameter subgroup `c` of
`G(F_∞)`, every `t` and every `x ∈ V`. With the commutation with `K_∞` and `G(𝔸_f)`,
`canonicalL2Commute_of_oneParameter`, applied with `hgen` and `hcov` to the invariant
subspace `V`, gives `P R(a) x = R(a) P x` for every `a ∈ G(𝔸_F)` and `x ∈ V`. (Its proof
shows that the elements of `G(F_∞)` commuting with `P` on `V` form a subgroup containing
the one-parameter subgroups, hence the identity component by `hgen`, and `K_∞`, hence
all of `G(F_∞)` by `hcov`, and then writes `a ∈ G(𝔸_F)` as a product of an archimedean
and a finite adelic element.)

**Invariance of `W`.** For `w ∈ W` and `a ∈ G(𝔸_F)`, `w ∈ V` and
`R(a) w = R(a) P w = P R(a) w ∈ W`. Thus `W` is a closed invariant subspace of `V`, and
irreducibility of `V` gives `W = 0` or `W = V`. In the first case `M ≤ W` is zero. In the
second, closure recovery gives
`M = W ⊓ canonicalL2FiniteSubmodule hG K = V ⊓ canonicalL2FiniteSubmodule hG K`.

## Source

The statement proved here is the cuspidal number-field case of the irreducibility clause
of Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 6.6.2,
printed pp. 170–171 (PDF pp. 184–185). For an irreducible unitary representation `V` of
`G(𝔸_F)`, that clause says that the `K`-finite vectors of `V` form an irreducible
`(𝔤, K_∞) × G(𝔸_f)`-module.

**The proof in Getz and Hahn.** Their proof factors `V` and does not argue on the adelic
representation directly. Theorem 6.6.1, printed p. 170 (PDF p. 184), gives a
Hilbert-space tensor factorization `V ≅ V_∞ ⊗ V^∞` into irreducible unitary
representations of `G(F_∞)` and `G(𝔸_f)`. By (6.25) this induces an isomorphism between
the finite vectors of `V` and the algebraic tensor product of the finite vectors of the
two factors. Irreducibility then follows from two local results: the archimedean
Theorem 4.4.9, printed p. 119 (PDF p. 134), and the non-archimedean Proposition 5.3.8,
printed p. 141 (PDF p. 156). The printed proof says "Lemma 4.4.9"; the October 2026
errata of Getz and Hahn, p. 2, §6.6, correct this to Theorem 4.4.9. Theorem 4.4.10 enters
the proof of Theorem 6.6.2 only for its last assertion, that representations with
isomorphic finite vectors are unitarily equivalent. That assertion is not part of the
statement proved here.

**The proof in this module.** The Lean proof is a direct proof on the action of
`G(𝔸_F)` on `V` and uses no tensor factorization. It takes the orthogonal projection `P`
onto the closure `W` of `M` and shows that `P` commutes with `K_∞` and with `G(𝔸_f)`. It
derives the weak Lie relation for `P`, and the bounded infinitesimal intertwining theorem
turns this relation into commutation with the smooth one-parameter subgroups of
`G(F_∞)`. Generation and coverage then give commutation with `G(𝔸_F)`. Closure recovery
identifies the finite vectors of `W` with `M`.

**Comparison with the local argument.** The passage from stability under the Lie algebra
to invariance under the group corresponds to a local argument in Wallach, *Real
Reductive Groups I* (1988). The Proposition of §1.6.6, printed pp. 34–35 (PDF
pp. 54–55), says that for connected `G` the closure of a `𝔤`-stable subspace of analytic
vectors is `G`-invariant. Its proof expands `t ↦ ⟪π(exp tX) v, w⟫` as a power series and
uses that `exp 𝔤` generates `G`. Theorems 3.4.10–3.4.12 are on printed pp. 85–86 (PDF
pp. 105–106); Wallach's 3.4.11 and 3.4.12 are the sources that Getz and Hahn cite for
their Theorems 4.4.10 and 4.4.9. The proof of Theorem 3.4.10 applies the Proposition of
§1.6.6 with `G = K G⁰` to the `(𝔤, K)`-submodule generated by a nonzero `K`-finite vector
of an irreducible unitary representation, so the closure of that submodule is the whole
space. The proofs of Theorems 3.4.11 and 3.4.12 reuse this argument. In this module, the
bounded projection `P`, the weak Lie relation and the bounded infinitesimal intertwining
theorem replace analytic vectors and power series. Generation of `G(F_∞)⁰` by smooth
one-parameter subgroups (`OneParameterSubgroupGenerationStatement`) replaces generation
by `exp 𝔤`. `InfiniteAdelicCompactComponentCoverageStatement` supplies the decomposition
`G(F_∞) = K_∞ G(F_∞)⁰`.

Registered sources `getz-hahn-2024-automorphic-representations` (SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`),
`getz-hahn-2024-errata-2026-10` and `wallach-1988-real-reductive-groups-i` (SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`).
