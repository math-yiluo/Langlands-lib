# Proof of closure recovery for stable modules of finite cuspidal vectors

`Langlands.Global.adelicL2CuspidalClosureRecovery` proves
`AdelicL2CuspidalClosureRecoveryStatement`.

The argument is a general theorem, `canonicalL2ClosureRecovery_of_tupleBound`, followed by
its specialization. The general theorem concerns a subspace `M` of
`canonicalL2FiniteSubmodule hG K`, stable under `R(k)` for `k ∈ K_∞` and under `R(l)` for
`l ∈ G(𝔸_f)`, with an explicit tuple bound: for every open subgroup `L` of `G(𝔸_f)` and
every continuous matrix representation `τ : K_∞ → Mat_m(ℂ)`, the `m`-tuples of vectors of
`M` that are fixed by `L` and on which `K_∞` acts by `τ`
(`R(k) yᵢ = ∑ⱼ τ(k)ⱼᵢ yⱼ`) lie in a finite-dimensional space of tuples. Its conclusion is
`M.topologicalClosure ⊓ canonicalL2FiniteSubmodule hG K = M`. It does not mention a
cuspidal or irreducible subspace. For the statement, `M ≤ V ⊓ canonicalL2FiniteSubmodule`
and the tuple bound comes from `adelicL2CuspidalJointAdmissibility`, as described below.

The inclusion of `M` in the finite vectors of its closure is immediate from the
hypothesis `M ≤ V ⊓ canonicalL2FiniteSubmodule hG K`. For the converse, let `x` be a
finite vector of the closure of `M`; by `mem_canonicalL2FiniteSubmodule` it is fixed by
an open subgroup `L` of `G(𝔸_f)`.

**A compact level.** Let `U₀` be the intersection of `L` with the compact open subgroup
`FiniteAdelicGroupPoints.compactOpenSubgroup F G`. It is an open subgroup, hence closed,
and it is compact as a closed subset of a compact set
(`FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup`). The archimedean part `K_∞`
is compact by `IsMaximalCompactSubgroup.isMaximalCompact_comap_ofInfinite`. Both are
second countable as subspaces of the second-countable point groups of
`Langlands.Global.AdelicGroupPolish`.

**The two actions.** Let `π` be the action of `K_∞` and `ρ` the action of `U₀`, both
obtained by composing `canonicalL2BoundedRightAction` with the inclusions `ofInfinite`
and `ofFinite`. They act by isometries (`norm_canonicalL2RightAction`), their orbit
maps are continuous (`continuous_canonicalL2RightAction_orbit` composed with the
continuous inclusions), and they commute because the images of `ofInfinite` and
`ofFinite` commute in `G(𝔸_F)` (`AdelicGroupPoints.factors_commute`). The linear
representation underlying `π` is, by extensionality, the restricted representation in
the definition of `canonicalL2FiniteSubmodule`, so every vector of `M` and the vector
`x` are `K_∞`-finite for `π`.

**The hypotheses of abstract recovery.** `M` is stable under `π` and `ρ` by assumption.
A vector of `M` is fixed by an open subgroup `L'` of `G(𝔸_f)`, so by the open subgroup
`L' ∩ U₀` of `U₀`. For a matrix representation `τ` of `K_∞`,
`adelicL2CuspidalJointAdmissibility` at the open level `U₀` gives a finite-dimensional
space `A` of tuples characterized by membership in `V`, `U₀`-invariance and the `τ`
relation; a tuple of vectors of `M` with these properties lies in `A`, since `M ≤ V`.
The vector `x` is fixed by `U₀ ≤ L`. In the general theorem the space `A` is the one
given by the tuple bound at the level `U₀`.

`Langlands.Archimedean.compactFiniteClosureRecovery` now gives `x ∈ M`.

## Correspondence with the source

The source is Jayce R. Getz and Heekyoung Hahn, *An Introduction to Automorphic
Representations, with a view toward trace formulae*, Graduate Texts in Mathematics 300,
Springer, 2024. `AdelicL2CuspidalClosureRecoveryStatement.md` explains how the statement
corresponds to it.

- **The closure step.** Theorems 4.4.9 and 4.4.10, printed p. 119 (PDF p. 134), compare an
  admissible (respectively unitary) Hilbert representation of a real reductive group with
  its `(𝔤, K)`-module; Getz and Hahn quote them from Wallach, *Real Reductive Groups I*,
  Theorems 3.4.12 and 3.4.11, without proof, and use Theorem 4.4.9 for the
  irreducibility of `V_fin` in the proof of Theorem 6.6.2, printed p. 171 (PDF p. 185).
  The statement proved here is the part of this comparison saying that a submodule is
  recovered from its closure as the finite vectors of the closure. The Lean proof does
  not follow Wallach: it uses only the compact groups `K_∞` and `U₀` and no Lie algebra,
  through `Langlands.Archimedean.compactFiniteClosureRecovery`, whose page explains its
  averaging argument.
- **The two compact groups.** In §6.6, printed p. 170 (PDF p. 184), Getz and Hahn write
  `K = K_∞ K^∞` with `K_∞` a maximal compact subgroup of `G(F_∞)` and `K^∞` a compact
  open subgroup of `G(𝔸_F^∞)`. The level `U₀ = L ∩ FiniteAdelicGroupPoints.compactOpenSubgroup`
  of the proof is such a `K^∞`, chosen to fix the given vector `x`.
- **Admissibility at a fixed level.** The proof of Theorem 6.6.2, printed pp. 170–171
  (PDF pp. 184–185), shows through the isomorphism (6.25),
  `V_fin(τ)^{K^∞} ≅ V_{∞,fin}(τ) ⊗ V^{∞ K^∞}`, that the `K^∞`-fixed vectors of a given
  `K_∞`-type form a finite-dimensional space. In the Lean proof this finiteness, at the
  level `U₀` and for tuples on which `K_∞` acts by a matrix representation `τ`, is
  `adelicL2CuspidalJointAdmissibility`; its page explains its proof, which bounds these
  vectors by cusp forms as in the number-field case of the proof of Theorem 9.7.3 rather
  than through (6.25).

The October 2026 errata of Getz and Hahn (registered source
`getz-hahn-2024-errata-2026-10`) correct the displayed isomorphism at the top of printed
p. 171, whose left side should read `(π, V_fin)`, and the reference to "Lemma 4.4.9" in
the proof of Theorem 6.6.2, which should be Theorem 4.4.9; neither correction changes the
results used here.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
