# Roots, positive systems, Harish-Chandra parameters and Weyl quotients

Module `Langlands.Representation.RealReductive.HarishChandraParameter`, namespace
`Langlands.RealReductive`. Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group
with Lie algebra `𝔤 = R.lieAlgebra`, complexification `𝔤_ℂ = R.complexLieAlgebra = ℂ ⊗_ℝ 𝔤`,
complexified compact part `𝔨_ℂ = R.kAlgebra` (module
`Langlands.Representation.RealReductive.LieAlgebra`), adjoint representation `R.adjoint`
(module `…RealReductive.InnerType`) and trace form `traceForm X Y = Tr_{𝔸/ℝ}(L_{XY})` (module
`…RealReductive.Parabolic`). The identity component `G⁰`, `R.identityComponent` and the compact
Cartan subgroup `R.compactCartanSubgroup 𝔥` are those of the module
`…RealReductive.CompactCartan`. The module is the item D7.1″ of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP7).

Forms are `ℝ`-linear maps `𝔟 →ₗ[ℝ] ℂ` on a Lie subalgebra `𝔟` of `𝔤`, that is, `ℂ`-linear
forms on `𝔟_ℂ`. The roots, positive systems and the pairing are defined for every Lie
subalgebra `𝔟`; in the applications `𝔟 = 𝔥 ∩ 𝔨` for an elliptic Cartan subalgebra `𝔥`, and
`𝔟 = 𝔥` for a compact one. The characters, parameters and Weyl groups are defined for every
Lie subalgebra `𝔥`, with `B = R.compactCartanSubgroup 𝔥`, and are meant for a compact Cartan
subalgebra `𝔥`. A Greek `λ` is written `lam` in Lean.

## Weyl quotients of subgroups

For subgroups `S` and `B` of any group:

- `weylNormalizer S B = S ⊓ Subgroup.normalizer B`, the normalizer `N_S(B)`.
- `weylConjugation S B : N_S(B) →* MulAut B`, the conjugation action (Mathlib's
  `Subgroup.normalizerMonoidHom` composed with the inclusion of `N_S(B)` in the normalizer).
- `weylQuotient S B` (an `abbrev`) is `N_S(B)` modulo the kernel of `weylConjugation S B`;
  `weylConjugation_ker` proves that this kernel is the centralizer
  `Z_S(B) = S ⊓ Subgroup.centralizer B`, viewed in `N_S(B)`. So `weylQuotient S B` is
  `W(B : S) = N_S(B)/Z_S(B)` (Knapp 1986, §IV.9, printed p. 101; Knapp–Zuckerman 1982, Part I,
  §1, printed p. 394), with the group structure of a quotient by a kernel.

## Roots and positive systems

For a Lie subalgebra `𝔟` of `𝔤`:

- `R.rootSpace 𝔟 α : Submodule ℂ 𝔤_ℂ` is the intersection over `X ∈ 𝔟` of the kernels of
  `ad(1 ⊗ X) − α(X)`; `mem_rootSpace`: `Y` lies in it if and only if `[1 ⊗ X, Y] = α(X) Y` for
  every `X ∈ 𝔟`.
- `R.IsRoot 𝔟 α`: `α ≠ 0` and its root space is not `0`. For a compact Cartan subalgebra these
  are the roots of `(𝔤_ℂ, 𝔟_ℂ)` (Knapp 1986, Chapter IX, printed p. 310).
- `R.IsCompactRoot 𝔟 α`: a root whose root space lies in `𝔨_ℂ`. Roots that are not compact are
  noncompact.
- `R.IsRegularElement 𝔟 X₀`: `α(X₀) ≠ 0` for every root `α`.
- `R.positiveRootsOf 𝔟 X₀ = {α | R.IsRoot 𝔟 α ∧ 0 < Im α(X₀)}`, and `R.IsPositiveSystem 𝔟 Δ`
  says `Δ = R.positiveRootsOf 𝔟 X₀` for a regular `X₀` (the roots in the Weyl chamber of `X₀`;
  Knapp 1986, (9.49), printed p. 310). The condition `IsRoot` restricts the half-space of all
  forms to roots. `IsPositiveSystem.isRoot`: a positive system consists of roots.
- `IsSimpleRoot Δ α`: `α ∈ Δ` and `α` is not the sum of two elements of `Δ`.
- `rho Δ = ½ ∑ᶠ_{α ∈ Δ} α`, a `finsum`. The roots of `𝔟` are finite in number, for every Lie
  subalgebra `𝔟`: given finitely many distinct roots, choose `X ∈ 𝔟` outside the finite union
  of the kernels of their pairwise differences (proper subspaces of `𝔟`). Then nonzero vectors
  of their root spaces are eigenvectors of the single operator `ad(1 ⊗ X)` with distinct
  eigenvalues, hence linearly independent, so there are at most `dim_ℂ 𝔤_ℂ` roots. (The
  operators `ad(1 ⊗ X)`, `X ∈ 𝔟`, need not commute when `𝔟` is not abelian.) So for a positive
  system this is the finite sum `ρ_Δ`. The module does not prove the finiteness; on an
  infinite set, `finsum` is `0`.

## The pairing and the reflections

- `R.IsCorootVector 𝔟 α H` (`H ∈ 𝔟`): `−Tr(H X) = Im α(X)` for every `X ∈ 𝔟`.
- `R.corootVector 𝔟 α` is a coroot vector of `α` chosen by `Classical.choose` when one exists,
  and `0` otherwise (`isCorootVector_corootVector`). For `𝔟 ⊆ 𝔨` the form `−Tr` is positive
  definite on `𝔟` (for `X ∈ 𝔨`, `−Tr(XX) = Tr(X†X) > 0` by the positivity of `†`), so the
  coroot vector exists and is unique: it is the vector `H_α` dual to the real form
  `X ↦ Im α(X)`. The module does not prove this.
- `R.rootPairing 𝔟 λ α = Im λ(H_α)`, the pairing `⟨λ, α⟩`. On imaginary-valued forms it is the
  inner product dual to `−Tr`. Knapp's pairing comes from another invariant form positive on
  `𝔨`. When `𝔟` is the compact part `𝔥 ∩ 𝔨` of an elliptic Cartan subalgebra `𝔥`, in
  particular a compact Cartan subalgebra itself, `𝔟` is the direct sum of its intersections
  with the centre and with the simple ideals of `𝔤`, and a root `α` vanishes on all of these
  summands but the one in a single simple ideal. On that simple ideal the two invariant forms
  differ by a positive factor, so the two dual vectors of `α` differ by a positive factor, and
  the signs of `⟨λ, α⟩` and the reflections below are Knapp's. For a general subalgebra
  `𝔟 ⊆ 𝔨` the vector `H_α` can have components in several simple ideals, and then the
  comparison can fail. In `SU(2)³` with `X = diag(i/2, −i/2)`, let `𝔟` be the plane of the
  elements `(xX, yX, (x + y)X)`; the root `α` of the first factor has `Im α = x`. Realize the
  group once by `(A, B, C) ↦ diag(A, B, C)` and once by `(A, B, C) ↦ diag(A, B, C, C)`. In the
  coordinates `(x, y)` the two forms `−Tr` on `𝔟` have Gram matrices proportional to
  `[[2, 1], [1, 2]]` and `[[3, 2], [2, 3]]`, and the two vectors `H_α` are positive multiples of
  `(2, −1)` and `(3, −2)`. For `Im λ = 3x + 5y` the two pairings `⟨λ, α⟩` have opposite signs,
  and the two reflections `s_α` send `(1, 0)` to `(−1, 1)` and to `(−1, 4/3)`.
- `R.IsDominant 𝔟 Δ λ`: `⟨λ, α⟩ ≥ 0` for every `α ∈ Δ`. `R.IsRegularParameter 𝔟 λ`:
  `⟨λ, α⟩ ≠ 0` for every root `α`.
- `R.rootReflection 𝔟 α : 𝔟 →ₗ[ℝ] 𝔟` is
  `s_α X = X − 2 (Im α(X) / Im α(H_α)) H_α` (`rootReflection_apply`).

## Characters, parameters and Weyl groups of `B`

For a Lie subalgebra `𝔥` of `𝔤`, with `B = R.compactCartanSubgroup 𝔥`:

- `R.IsCharacterDifferential 𝔥 ξ ν`, for `ξ : B →* ℂˣ` and a form `ν` on `𝔥`: `ξ(b) = e^{ν(X)}`
  whenever `b = exp X` with `X ∈ 𝔥` (`R.exp`, module `…RealReductive.LieAlgebra`). For a compact
  Cartan subalgebra, `exp 𝔥 ⊆ B`, and this is `ξ(exp X) = e^{ν(X)}` for all `X ∈ 𝔥`.
- `R.IsAnalyticallyIntegral 𝔥 ν`: `ν` is the differential of a continuous character of `B` (the
  lattice `dX^*(B)`).
- `R.IsHarishChandraParameter 𝔥 λ`: there is a positive system `Δ` of the roots of `𝔥` such
  that `λ` is dominant for `Δ` and `λ − ρ_Δ` is analytically integral (Knapp 1986, §XII.7,
  printed pp. 460–461, Remark (2) after Theorem 12.26 and Corollary 12.27; Harish-Chandra 1966,
  §1, printed p. 3). Dominance refers to the witness `Δ`. The analytic integrality of
  `λ − ρ_Δ` does not depend on the positive system: every root is the differential of the
  character by which `B` acts on its one-dimensional root space, and `ρ_Δ − ρ_Δ'` is a sum of
  roots for any two positive systems `Δ`, `Δ'`, so it is analytically integral. Knapp states
  the condition as analytic integrality of `λ + ρ_Δ` (his `λ + δ`); this is equivalent, since
  `2ρ_Δ` is a sum of roots. The module does not prove these facts.
- `R.compactWeylGroup 𝔥 = weylQuotient G⁰ B`, the group `W(B : G⁰)` of Harish-Chandra's
  character formula.
- `R.ambientWeylGroup 𝔥`, for a Lie subalgebra `𝔥` of `R.identityComponent.lieAlgebra`, is
  `weylQuotient ⊤ B′` with `B′` the image in `G` of
  `R.identityComponent.compactCartanSubgroup 𝔥`: the group `W(B : G)` for the torus of the
  identity component, with normalizer and centralizer taken in all of `G`.
- `R.weylAct 𝔥 n hn λ` is the form `X ↦ λ(Ad(n)⁻¹ X)` (`weylAct_apply`), for `n ∈ G` and a
  proof `hn` that `Ad(n)⁻¹` maps `𝔥` into `𝔥`. For a compact Cartan subalgebra and `n` in the
  normalizer of the connected group `B = exp 𝔥`, `Ad(n)` preserves `𝔥` (the Lie algebra of
  `B`); the module does not prove this, and takes the preservation as an argument.
- `R.IsWeylConjugate 𝔥 λ λ'`: `λ' = n · λ` for some `n ∈ N_{G⁰}(B)` (with a proof that
  `Ad(n)⁻¹` preserves `𝔥`).
- `R.RegularParameterOrbit 𝔥` is the quotient (`Quot`) of the regular Harish-Chandra parameters
  by `IsWeylConjugate`: the `W(B : G⁰)`-orbits of regular parameters.
- `R.IsRealizedReflection R' 𝔟 α`, for a real reductive group `R' : RealReductiveGroup 𝔸 G'`
  on the same algebra: some `h ∈ G'` satisfies `h X h⁻¹ = s_α X` in `𝔸` for every `X ∈ 𝔟`.
  Such an `h` acts on `𝔟` as `s_α`. Taking `R` to be the identity component of a group and `R'`
  the group itself compares a root of the identity component with the elements of the whole
  group, through conjugation in `𝔸`.

## Sources

- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
  §1, printed p. 3: the characters of `B` as a lattice of forms, the roots of `(𝔤, 𝔟)` and
  their pairing.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §XII.7 (printed p. 460), integral forms, a positive system
  making `λ` dominant and the simple compact roots; Chapter IX (printed p. 310), the roots of
  `(𝔤_ℂ, 𝔟_ℂ)`, positive systems (9.49) and `W_K = W(B : G)`; §IV.9 (printed p. 101),
  `W(T : G) = N_G(T)/Z_G(T)`.
- A. W. Knapp and G. J. Zuckerman, *Classification of irreducible tempered representations of
  semisimple groups*, Ann. of Math. 116 (1982), Part I, §1, printed p. 394:
  `W(B : G) = N_G(B)/Z_G(B)`.
