# The contravariant Jacquet module

The module `Langlands.Representation.RealReductive.JacquetModule` defines Wallach's
Jacquet module `V^*[𝔫]` of a `(𝔤_ℂ, K)`-module and the lattice of its `𝔤_ℂ`-stable
subspaces. It builds on `ParabolicPair.complexNilradical` (the complexified nilradical
`𝔫_ℂ`) and `GKModule.nilradicalPower P X k` (the subspaces `𝔫^k X`, with `𝔫^0 X = X` and
`𝔫^{k+1} X` spanned by the vectors `Y · w`, `Y ∈ 𝔫_ℂ`, `w ∈ 𝔫^k X`) from the module
`Langlands.Representation.RealReductive.ComplexNilradical`.

## Definitions

- `GKModule.jacquetModule X P : Submodule ℂ (Module.Dual ℂ X.Space)` is
  `⨆ k, (nilradicalPower P X k).dualAnnihilator`: the linear forms on `X` that vanish
  on `𝔫^k X` for some `k`. The subspaces `𝔫^k X` decrease in `k`, so their annihilators
  increase and the supremum is their union.
- `GKModule.IsLieStableDual X W` says that a subspace `W` of the algebraic dual of `X`
  is stable under the transposes `λ ↦ λ ∘ π(Y)`, `Y ∈ 𝔤_ℂ`, of the Lie operators. The
  contragredient action of `𝔤_ℂ` on the dual is `Y · λ = -λ ∘ π(Y)`, so these are its
  stable subspaces.
- `GKModule.JacquetSubmodules X P` is the subtype of subspaces `W` with
  `W ≤ X.jacquetModule P` and `X.IsLieStableDual W`, ordered by inclusion.

## Source

Wallach, *Real Reductive Groups I* (1988), §4.1.4, printed p. 110: for a `𝔤`-module `V`,
`V^*[𝔫] = {μ ∈ V^* | 𝔫^k μ = 0 for some k}`, where `𝔫` acts on `V^*` by the
contragredient action. Wallach also writes `V^*[𝔫] = ⋃_{k ≥ 0} (V/𝔫^k V)^*` (same page),
which is the form of the definition here. The two agree: `𝔫^k μ = 0` means that
`μ(Y_1 ⋯ Y_k v) = 0` for all `Y_i ∈ 𝔫` and `v ∈ V`, that is, that `μ` vanishes on the span
`𝔫^k V` of these vectors, and this span is `nilradicalPower P X k`.

In §4.1.5 (printed p. 111) Wallach calls `j(V) = V^*[𝔫]` the Jacquet module of `V`, for a
minimal parabolic subalgebra with nilradical `𝔫`. The lemma of §4.1.4 shows that `V^*[𝔫]`
is a `𝔤`-submodule of `V^*`; in the proof of Theorem 4.2.1 (printed p. 112) the submodules
of `j(V)` are its `𝔤`-submodules, which are the elements of `JacquetSubmodules` when
`X.jacquetModule P` is itself stable.

The definitions use no hypothesis on `P` or `X`; the theorems about them that need a
minimal pair, admissibility or finite generation take these as hypotheses.
